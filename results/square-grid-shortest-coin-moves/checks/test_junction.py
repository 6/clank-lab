"""Exercise the certificate and the geometric and input-validation controls."""
import json
from copy import deepcopy
from pathlib import Path

from check_junction import check


def rejects(certificate, reason):
    try:
        check(certificate)
    except ValueError as error:
        if reason not in str(error):
            raise AssertionError(f"expected {reason!r}, got {str(error)!r}") from error
        return
    raise AssertionError(f"accepted corruption expected to fail with {reason!r}")


def main():
    source = Path(__file__).resolve().parents[1] / "data" / "junction.json"
    baseline = json.loads(source.read_text())
    if check(baseline) != [8, 8, 10, 10]:
        raise AssertionError("unexpected path lengths")
    missing = deepcopy(baseline)
    missing["anchors"].remove([0, 1])
    rejects(missing, "missing or ambiguous support")
    close = deepcopy(baseline)
    close["anchors"].append([0, -1])
    rejects(close, "two dot components too close")
    for location in ("anchor", "path"):
        for invalid in ([False, 1], [0.0, 1], [0, 1, 0]):
            changed = deepcopy(baseline)
            points = changed["anchors"] if location == "anchor" else changed["paths"]["west"]
            index = points.index([0, 1]) if location == "anchor" else 0
            # Preserve both numeric coordinate values whenever the altered type permits it.
            points[index] = [invalid[0], points[index][1], *invalid[2:]]
            rejects(changed, "expected a pair of integers")
    print("baseline accepted; two geometric and six malformed-coordinate controls rejected")


if __name__ == "__main__":
    main()
