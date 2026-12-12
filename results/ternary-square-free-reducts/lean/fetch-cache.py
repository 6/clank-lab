"""Fetch the Mathlib cache needed by this proof's pinned Lean imports."""

import os
from pathlib import Path
import subprocess


def main():
    search_dirs = [Path(entry) for entry in os.environ["LEAN_SRC_PATH"].split(os.pathsep)]
    mathlib = next(directory.resolve() for directory in search_dirs
                   if (directory / "Mathlib.lean").is_file())
    lean = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
    sysroot = lean.resolve()
    seen = set()
    frontier = set()
    pending = [Path("Challenge.lean").resolve()]
    while pending:
        source = pending.pop()
        if source in seen or source.is_relative_to(sysroot):
            continue
        seen.add(source)
        if source.is_relative_to(mathlib):
            path = source.relative_to(mathlib).with_suffix("")
            frontier.add(".".join(path.parts))
            continue
        imports = subprocess.check_output(["lean", "--src-deps", source], text=True)
        pending.extend(Path(line).resolve() for line in imports.splitlines())
    if not frontier:
        raise SystemExit("No Mathlib imports found")
    print(f"Fetching cache for {len(frontier)} direct Mathlib dependencies", flush=True)
    result = subprocess.run(["lake", "exe", "mathlib/cache", "get", *sorted(frontier)])
    raise SystemExit(result.returncode)


if __name__ == "__main__":
    main()
