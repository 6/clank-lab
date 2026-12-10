"""Export the two Lean theorems, check them with nanoda, then check a false proof."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile


def corrupt_proof(source, destination):
    names = {0: ""}
    changed = 0
    with source.open("rb") as stream, destination.open("wb") as output:
        for line in stream:
            row = json.loads(line)
            if "in" in row and "str" in row:
                name = row["str"]
                prefix = names.get(name["pre"])
                if prefix is not None:
                    names[row["in"]] = ".".join(filter(None, (prefix, name["str"])))
            theorem = row.get("thm")
            if theorem and names.get(theorem["name"]) == "CoinMoving.firstArrival":
                theorem["value"] = theorem["type"]
                line = (json.dumps(row, separators=(",", ":"), sort_keys=True) + "\n").encode()
                changed += 1
            output.write(line)
    if changed != 1:
        raise ValueError(f"expected exactly one first-arrival proof, changed {changed}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("exporter", type=Path)
    parser.add_argument("nanoda", type=Path)
    args = parser.parse_args()
    exporter, nanoda = args.exporter.resolve(), args.nanoda.resolve()
    source = Path(__file__).resolve().parents[1] / "lean"
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=source, text=True).strip()
        subprocess.run(["lean", "-j1", "--trust=0", "-o", str(work / "FirstArrival.olean"),
                        "FirstArrival.lean"], cwd=source, check=True)
        env = dict(os.environ, LEAN_SYSROOT=prefix, LEAN_PATH=os.pathsep.join(
            (str(work), str(Path(prefix) / "lib" / "lean"))))
        proof = work / "proof.jsonl"
        with proof.open("wb") as stream:
            subprocess.run([exporter, "FirstArrival", "--", "CoinMoving.firstArrival",
                            "CoinMoving.separated"], cwd=source, env=env, stdout=stream, check=True)
        bad = work / "false.jsonl"
        corrupt_proof(proof, bad)
        for file in (proof, bad):
            config = {"export_file_path": file.name,
                      "permitted_axioms": ["Classical.choice", "Quot.sound", "propext"],
                      "unpermitted_axiom_hard_error": True, "nat_extension": True,
                      "string_extension": True, "num_threads": 2, "pp_to_stdout": True,
                      "print_success_message": True}
            (work / "config.json").write_text(json.dumps(config))
            run = subprocess.run([nanoda, "config.json"], cwd=work, text=True,
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            digest = hashlib.sha256(file.read_bytes()).hexdigest()
            if file == proof:
                if run.returncode or "Checked 1601 declarations with no errors" not in run.stdout:
                    raise RuntimeError(run.stdout)
                print("1601 declarations checked:", digest)
            else:
                if run.returncode == 0 or "self.def_eq(u, v)" not in run.stdout:
                    raise RuntimeError("unexpected control result: " + run.stdout)
                print("altered first-arrival proof rejected:", digest)


if __name__ == "__main__":
    main()
