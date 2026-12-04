"""Build the import graph, check every printed axiom list, and optionally replay exports."""
import argparse
from graphlib import TopologicalSorter
import os
from pathlib import Path
import re
import subprocess
import sys

from check_export import GLS, STANDARD


MATHLIB_COMMIT = "c44e0c8ee63ca166450922a373c7409c5d26b00b"
# Each of these theorems specializes the explicitly stated published hardness input.
USES_GLS = {
    "HomHardness.cycleSource",
    "HomHardness.forestSource",
    "HomGraphConclusion.prime_of_easy_coordinate",
    "HomGraphConclusion.composite_of_easy_coordinates",
    "HomGraphConclusion.prime_power_dichotomy",
    "HomGraphConclusion.fixed_modulus_dichotomy",
}
PRINTED = re.compile(
    r"'([^']+)' (?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)"
)


def measured(label, argv, work, *, cwd, env=None, show=False):
    out = work / f"{label}.out"
    timing = work / "commands.tsv"
    with out.open("wb") as stream:
        proc = subprocess.run(
            ["/usr/bin/time", "-a", "-o", str(timing), "-f", label + "\t%U\t%S\t%M",
             *map(str, argv)], stdout=stream, cwd=cwd, env=env, check=False
        )
    print(timing.read_text().splitlines()[-1], flush=True)
    if proc.returncode:
        print(out.read_bytes()[-3000:].decode(errors="replace"), file=sys.stderr)
        raise SystemExit(f"{label} exited {proc.returncode}")
    if show:
        print(out.read_text().strip(), flush=True)
    return out


def imports(source):
    return re.findall(r"^import ([\w.]+)$", source, re.M)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mathlib", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("--fresh", action="store_true")
    args = parser.parse_args()
    base = Path(__file__).resolve().parent
    mathlib, work = args.mathlib.resolve(), args.work.resolve()
    modules = work / "modules"
    modules.mkdir()
    version = measured("lean-version", ["lean", "--version"], work, cwd=mathlib).read_text()
    pin = measured("mathlib-revision", ["git", "rev-parse", "HEAD"], work, cwd=mathlib)
    if "version 4.19.0," not in version or pin.read_text().strip() != MATHLIB_COMMIT:
        raise ValueError("The pinned Lean or Mathlib version differs")
    sources = {p.stem: p.read_text() for p in sorted(base.glob("*.lean"))}
    graph = {mod: [i for i in imports(src) if i in sources] for mod, src in sources.items()}
    dependencies = {i for src in sources.values() for i in imports(src) if i not in sources}
    if any(not i.startswith("Mathlib.") for i in dependencies):
        raise ValueError(f"Unknown local module in {sorted(dependencies)}")
    filenames = sorted(Path(*dep.split(".")).with_suffix(".lean") for dep in dependencies)
    if args.fresh:
        measured("mathlib-cache", ["lake", "exe", "cache", "get", *filenames], work, cwd=mathlib)
    path = measured("mathlib-path", ["lake", "env", "printenv", "LEAN_PATH"], work, cwd=mathlib)
    env = dict(os.environ, LEAN_PATH=str(modules) + ":" + path.read_text().strip())
    cache = mathlib / ".lake/build/lib/lean"
    missing = [file for file in filenames if not (cache / file.with_suffix(".olean")).exists()]
    if missing:
        # A partial local cache can omit individual direct imports. Retain the full
        # compiled module tree in this overlay so Lean also resolves sibling imports.
        measured("mathlib-overlay", ["cp", "-as", cache / "Mathlib", modules], work, cwd=mathlib)
        for file in missing:
            out = modules / file.with_suffix(".olean")
            out.parent.mkdir(parents=True, exist_ok=True)
            measured("cache-" + file.stem, ["lean", "--root=.", "-o", out, file],
                     work, cwd=mathlib, env=env)
    headline = {
        name: {a.strip() for a in raw.split(",") if a.strip()}
        for name, raw in PRINTED.findall((base / "final-axioms.txt").read_text())
    }
    if len(headline) != 8:
        raise ValueError("Expected eight headline theorem statements in the saved transcript")
    observed_headline = {}
    pure, cited = set(), set()
    order = tuple(TopologicalSorter(graph).static_order())
    for mod in order:
        log = measured(mod, ["lean", f"--root={base}", "-DwarningAsError=true", "-o",
                             modules / f"{mod}.olean", base / f"{mod}.lean"],
                       work, cwd=mathlib, env=env).read_text()
        expected = re.findall(r"^#print axioms ([^\s]+)$", sources[mod], re.M)
        seen = {}
        for name, raw in PRINTED.findall(log):
            axioms = {a.strip() for a in raw.split(",") if a.strip()}
            allowed = STANDARD | ({GLS} if name in USES_GLS else set())
            if not axioms <= allowed or (name in USES_GLS and GLS not in axioms):
                raise ValueError(f"Unexpected axiom list for {name}: {sorted(axioms)}")
            seen[name] = axioms
            if name in headline:
                observed_headline[name] = axioms
        for short in expected:
            matches = [n for n in seen if n == short or n.endswith("." + short)]
            if len(matches) != 1:
                raise ValueError(f"{mod}: expected one axiom audit for {short}, found {matches}")
            name = matches[0]
            (cited if GLS in seen[name] else pure).add(name)
        print(f"{mod}: audited {len(expected)} declarations", flush=True)
    if observed_headline != headline:
        raise ValueError("Lean output differs from the saved headline axiom transcript")
    if cited != USES_GLS or not pure:
        raise ValueError("The public axiom audit is incomplete")
    exporter, kernel = os.getenv("HOM_LEAN4EXPORT"), os.getenv("HOM_NANODA")
    if not (exporter or kernel):
        return
    if not (exporter and kernel):
        raise ValueError("Set HOM_LEAN4EXPORT and HOM_NANODA together")
    root = work / "ReplayMain.lean"
    root.write_text("".join(f"import {module}\n" for module in order))
    measured("replay-imports", ["lean", f"--root={work}", "-DwarningAsError=true", "-o",
                                 modules / "ReplayMain.olean", root], work, cwd=mathlib, env=env)
    for label, names in (("transfer", pure), ("hardness", cited)):
        index = work / f"{label}.names"
        index.write_text("\n".join(sorted(names)) + "\n")
        export = measured(label + "-export", [exporter, "ReplayMain", "--", *sorted(names)],
                          work, cwd=mathlib, env=env)
        conf = work / f"{label}.json"
        cmd = [sys.executable, "-B", base / "check_export.py", export, conf, index]
        if label == "hardness":
            cmd.append("--gls")
        measured(label + "-inspect", cmd, work, cwd=mathlib, show=True)
        log = measured(label + "-nanoda", [kernel, conf], work, cwd=mathlib).read_text()
        match = re.search(r"^Checked \d+ declarations with no errors$", log, re.M)
        if not match or (label == "hardness" and f"axiom {GLS}" not in log):
            raise ValueError(f"Incomplete nanoda verification for {label}")
        print(match.group(), flush=True)


if __name__ == "__main__":
    main()
