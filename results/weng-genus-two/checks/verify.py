"""Regenerate and cross-check the genus-two finite certificates."""

import argparse
import copy
import hashlib
import json
import runpy
import subprocess
import sys
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory

from certificate_format import APPROVED_SHA256, approved_replay_bytes, certificate_bytes


CHECKS = Path(__file__).resolve().parent
DATA = CHECKS.parent / "data"
FINITE = CHECKS / "finite" / "replay.py"
LOW = CHECKS / "low-rank" / "replay.py"
INDEPENDENT = CHECKS / "independent" / "check.py"
LOW_RANKS = ("--first-rank", 2, "--last-rank", 3)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def invoke(script, *args, rejection=None):
    result = subprocess.run(
        [sys.executable, "-B", str(script), *map(str, args)],
        capture_output=True,
        timeout=300,
        check=False,
    )
    if rejection is None:
        require(
            result.returncode == 0 and not result.stderr and result.stdout,
            f"{script.name} exited {result.returncode} with stderr {result.stderr.decode(errors='replace')!r}",
        )
    else:
        require(
            result.returncode == 1 and not result.stdout and result.stderr == (rejection + "\n").encode("ascii"),
            f"{script.name} gave exit {result.returncode} and stderr {result.stderr.decode(errors='replace')!r}, "
            f"expected exit 1 with {rejection!r}",
        )
    return result.stdout


def field_rows(certificate):
    return {row["q"]: row for row in certificate["fields"]}


def write_certificate(path, certificate):
    path.write_bytes(certificate_bytes(certificate))
    return path


def read_release(path):
    raw = path.read_bytes()
    decoded = approved_replay_bytes(raw, path.name)
    print(f"{path.name}: release SHA-256 {hashlib.sha256(raw).hexdigest()}", flush=True)
    print(f"{path.name}: decoded SHA-256 {APPROVED_SHA256[path.name]}", flush=True)
    return decoded


def verify_certificates(finite, low, full):
    if full:
        for name, path, official, primary, options in (
            ("Ranks 4–12", DATA / "finite.json", finite, FINITE, ()),
            ("Ranks 2–3", DATA / "low-rank.json", low, LOW, LOW_RANKS),
        ):
            require(invoke(primary) == official, f"{name} producer differs from the certificate")
            require(
                invoke(INDEPENDENT, *options, "--certificate", path) == official,
                f"{name} independent replay differs from the certificate",
            )
            rows = field_rows(json.loads(official))
            require(len(rows) == 26 and sum(row["count"] for row in rows.values()) == 43492,
                    f"{name} does not have the expected field and input totals")
            print(f"{name}: both replays reproduced all 26 fields and 43,492 inputs", flush=True)
    else:
        finite = field_rows(json.loads(finite))
        low = field_rows(json.loads(low))
        for q in (2, 3, 4):
            require(json.loads(invoke(FINITE, "--field", q)) == finite[q], f"finite producer differs at q={q}")
            require(json.loads(invoke(LOW, q)) == {"fields": [low[q]]}, f"low-rank producer differs at q={q}")
            for row, options in ((finite[q], ()), (low[q], LOW_RANKS)):
                require(json.loads(invoke(INDEPENDENT, q, *options)) == {"fields": [row]},
                        f"independent replay differs at q={q}, rank {row['ranks'][0]['n']}")
        print("Ranks 2–12: both replays agreed at q=2, 3, 4", flush=True)


def verify_curves(directory, finite, full):
    controls = CHECKS / "finite" / "controls.py"
    invoke(CHECKS / "low-rank" / "controls.py")
    print("Ranks 2 and 3: literal composition controls passed at q=3 and q=61", flush=True)
    references = {}
    for q in (3, 61) if full else (3,):
        output = invoke(controls, q)
        path = directory / f"curve-{q}.json"
        path.write_bytes(output)
        require(json.loads(invoke(controls, q, "--recover", path)) == finite[q],
                f"point-count and literal interpolation control differs at q={q}")
        references[q] = json.loads(output)
        print(f"Rank {references[q]['n']}: point-count and literal interpolation control passed at q={q}",
              flush=True)
    if full:
        literal = references[61]
        separate = json.loads(invoke(INDEPENDENT, "--hard-control"))
        require(
            tuple(separate[key] for key in ("q", "n", "N1", "N2", "u", "v"))
            == tuple(literal[key] for key in ("q", "n", "n1", "n2", "u", "v"))
            and [separate[key] for key in ("p0_without_prefactor", "a", "b")] == literal["values"][:3],
            "independent rank-twelve interpolation differs at q=61",
        )
        print("Rank 12: the independent point counts and interpolated coefficients agreed at q=61", flush=True)
    return references[3]


def verify_certificate_rejections(directory, finite, low):
    for certificate, rank, script, flag, options, missing_q in (
        (finite, 4, FINITE, "--check", (), 2),
        (low, 3, LOW, "--certificate", LOW_RANKS, 4),
    ):
        changed = copy.deepcopy(certificate)
        first = next(row for row in changed["fields"][0]["ranks"] if row["n"] == rank)["minima"][0]
        first["value"] = str(Fraction(first["value"]) + 1) if rank == 4 else "0"
        path = write_certificate(directory / f"changed-rank-{rank}.json", changed)
        invoke(script, flag, path, rejection=(
            "certificate differs from exact replay at q=2" if rank == 4
            else "REJECT certificate differs from the exact replay"
        ))
        invoke(INDEPENDENT, *options, "--certificate", path,
               rejection=f"REJECT changed margin 1 at q=2, n={rank}")
        print(f"Both replays rejected the changed margin at q=2, n={rank} with exit 1", flush=True)

        missing = {"fields": [row for row in certificate["fields"] if row["q"] != missing_q]}
        require(len(missing["fields"]) == len(certificate["fields"]) - 1,
                f"field omission requires one original q={missing_q} row")
        path = write_certificate(directory / f"omitted-field-{missing_q}.json", missing)
        invoke(script, flag, path, rejection=(
            "certificate does not have the full ordered field inventory" if rank == 4
            else "REJECT certificate differs from the exact replay"
        ))
        following_q = 3 if missing_q == 2 else 5
        invoke(INDEPENDENT, *options, "--certificate", path,
               rejection=f"REJECT missing or out-of-order field q={missing_q}: got q={following_q}")
        print(f"Both replays rejected the omission of q={missing_q} at rank {rank} with exit 1", flush=True)

    malformed = json.loads((DATA / "finite.json").read_bytes())
    numerator = malformed["fields"][0]["ranks"][0]["minima"][0]["value"][0]
    numerator.insert(0, 0)
    path = write_certificate(directory / "leading-zero.json", malformed)
    reason = "leading zero in integer limb array"
    invoke(FINITE, "--check", path, rejection=reason)
    invoke(INDEPENDENT, "--certificate", path, rejection=f"REJECT {reason}")
    print("Both replays rejected the noncanonical numerator with exit 1", flush=True)


def mutated_copy(source, path, before, after):
    code = source.read_bytes()
    require(code.count(before) == 1, f"expected one mutation site in {source}")
    path.write_bytes(code.replace(before, after))
    return path


def recurrence_values(backend, curve):
    n = curve["n"]
    replay = backend["Replay"](curve["q"], n)
    _, a, b, d = next(replay.coefficients(curve["u"], curve["v"], n))
    require(d > 0, "the curve control requires positive normalization")
    return Fraction(d, replay.taylor_den[n]), Fraction(a, d), Fraction(b, d)


def input_digest(pairs):
    lines = "".join(f"{u},{v}\n" for u, v in pairs)
    return hashlib.sha256(lines.encode("ascii")).hexdigest()


def verify_source_rejections(directory, finite, curve):
    # Reverse the sign of the factor 1/(1-q**(j+d)) in the composition recurrence.
    mutant = mutated_copy(
        INDEPENDENT, directory / "wrong-link.py",
        b"self.links.append([[-(den[m] // d) for d in row] for row in divisors])",
        b"self.links.append([[(den[m] // d) for d in row] for row in divisors])",
    )
    backend = runpy.run_path(str(INDEPENDENT))
    literal = tuple(map(Fraction, curve["values"][:3]))
    require(recurrence_values(backend, curve) == literal, "unmodified recurrence differs on the F3 curve")
    wrong = recurrence_values(runpy.run_path(str(mutant)), curve)
    require(
        wrong == (
            Fraction(22539502879, 31590),
            Fraction(7115467397420, 1825699733199),
            Fraction(-525_567_694_674, 22_539_502_879),
        ) and wrong[1] != literal[1],
        f"the reversed sign gave unexpected coefficients {wrong}",
    )
    invoke(mutant, 3, rejection="REJECT rank-five F3 quartic coefficient control failed")
    print(f"Rank-five F3 coefficient a changed from {literal[1]} to {wrong[1]}. The control rejected it with exit 1.",
          flush=True)

    # Change the F2 certificate's input list without rerunning the producer.
    forged = copy.deepcopy(finite[2])
    pairs = backend["weil_inputs"](2)
    pairs.remove((-3, 5))
    forged["count"] = len(pairs)
    forged["inputs_sha256"] = input_digest(pairs)
    path = write_certificate(directory / "forged-inputs.json", {"fields": [forged]})
    invoke(INDEPENDENT, 2, "--certificate", path, rejection="REJECT changed input cover at q=2")
    print("The independent checker rejected the forged F2 input cover with exit 1", flush=True)

    # Omit the realized F3 input (u,v)=(2,6) from the producer's enumeration.
    mutant = mutated_copy(
        FINITE, directory / "missing-trace.py",
        b"if all(num >= 0 for num, _ in scaled_margins(u, v, 1, q)):",
        b"if (q, u, v) != (3, 2, 6) and all(num >= 0 for num, _ in scaled_margins(u, v, 1, q)):",
    )
    pairs = backend["weil_inputs"](3)
    pairs.remove((2, 6))
    digest = input_digest(pairs)
    row = json.loads(invoke(mutant, "--field", 3))
    require(
        (row["q"], row["count"], row["inputs_sha256"]) == (3, finite[3]["count"] - 1, digest)
        and row["count"] == len(pairs),
        "producer mutation did not omit exactly the intended trace pair",
    )
    path = write_certificate(directory / "missing-trace.json", {"fields": [row]})
    invoke(INDEPENDENT, 3, "--certificate", path, rejection="REJECT changed input cover at q=3")
    print(f"F3 input count fell from {finite[3]['count']} to {row['count']}. "
          "The independent checker rejected it with exit 1.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--full", action="store_true", help="replay every field (default)")
    mode.add_argument("--quick", action="store_true", help="replay a few fields and run the corruption controls")
    args = parser.parse_args()
    finite_bytes = read_release(DATA / "finite.json")
    low_bytes = read_release(DATA / "low-rank.json")
    verify_certificates(finite_bytes, low_bytes, full=not args.quick)
    finite = json.loads(finite_bytes)
    low = json.loads(low_bytes)
    with TemporaryDirectory(prefix="genus-two-checks-") as temporary:
        directory = Path(temporary)
        rows = field_rows(finite)
        curve = verify_curves(directory, rows, full=not args.quick)
        verify_certificate_rejections(directory, finite, low)
        verify_source_rejections(directory, rows, curve)
    print("Quick check passed." if args.quick else "Full finite certificate check passed.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, TypeError, subprocess.TimeoutExpired) as error:
        sys.exit(f"REJECT {error}")
