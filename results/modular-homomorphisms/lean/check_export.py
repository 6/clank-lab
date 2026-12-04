"""Check named export bodies and configure a strict nanoda replay."""
import argparse
import hashlib
import json
from pathlib import Path


STANDARD = {"propext", "Classical.choice", "Quot.sound"}
GLS = "HomHardness.gls_theorem_1_5"


def inspect(source, expected):
    prefixes = {""}
    for name in expected:
        segments = name.split(".")
        prefixes.update(".".join(segments[:i]) for i in range(1, len(segments) + 1))
    names = {0: ""}
    found = set()
    digest = hashlib.sha256()
    with source.open("rb") as stream:
        for line in stream:
            digest.update(line)
            if line.startswith(b'{"str":') or (b'"in":' in line and b'"str":' in line):
                row = json.loads(line)
                part = row.get("str")
                if isinstance(part, dict) and part["pre"] in names:
                    parent = names[part["pre"]]
                    name = ".".join(filter(None, (parent, part["str"])))
                    if name in prefixes:
                        names[row["in"]] = name
            elif b'"thm":' in line or b'"def":' in line:
                row = json.loads(line)
                decl = row.get("thm", row.get("def"))
                if not isinstance(decl, dict):
                    continue
                name = names.get(decl["name"])
                if name in expected:
                    if not isinstance(decl.get("value"), int):
                        raise ValueError(f"No exported body for {name}")
                    found.add(name)
    if found != expected:
        raise ValueError(f"Missing named declaration bodies: {sorted(expected - found)}")
    return digest.hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("config", type=Path)
    parser.add_argument("names", type=Path)
    parser.add_argument("--gls", action="store_true")
    args = parser.parse_args()
    expected = set(args.names.read_text().split())
    if not expected:
        raise ValueError("An empty proof export is not a check")
    digest = inspect(args.source, expected)
    permitted = STANDARD | ({GLS} if args.gls else set())
    config = {
        "export_file_path": str(args.source.resolve()),
        "permitted_axioms": sorted(permitted),
        "unpermitted_axiom_hard_error": True,
        "nat_extension": True, "string_extension": True, "num_threads": 1,
        "pp_to_stdout": True, "print_axioms": True, "print_success_message": True,
    }
    args.config.write_text(json.dumps(config), encoding="utf-8")
    print(f"Exported bodies {len(expected)}, SHA-256 {digest}")


if __name__ == "__main__":
    main()
