"""Decode release margin arrays to the decimal rational JSON used by both replays."""

import hashlib
import json
from fractions import Fraction
from math import gcd

LIMB_BASE = 10**9
APPROVED_SHA256 = {
    "finite.json": "8d0ee9e268a6e2ecd9572e8ab7672a1d2f26c966b305a13563207524eb166a74",
    "low-rank.json": "d5a91e3dc1441162e484b6b18c418375a437daf828211f8c8ba0352d804a83be",
}


def certificate_bytes(certificate):
    return (json.dumps(certificate, separators=(",", ":")) + "\n").encode("ascii")


def limb_integer(limbs):
    if not isinstance(limbs, list) or not limbs:
        raise ValueError("expected a nonempty integer limb array")
    if len(limbs) > 1 and limbs[0] == 0:
        raise ValueError("leading zero in integer limb array")
    result = 0
    for limb in limbs:
        if type(limb) is not int or not 0 <= limb < LIMB_BASE:
            raise ValueError("integer limb outside its range")
        result = result * LIMB_BASE + limb
    return result


def replay_bytes(raw, *, require_limbs=False):
    """Decode canonical release JSON, or return an existing replay's JSON unchanged."""
    certificate = json.loads(raw)
    margins = [
        margin
        for field in certificate["fields"]
        for rank in field["ranks"]
        for margin in rank["minima"]
    ]
    if not require_limbs and not any(isinstance(margin["value"], list) for margin in margins):
        return raw
    if certificate_bytes(certificate) != raw:
        raise ValueError("certificate is not canonical JSON")
    for margin in margins:
        value = margin["value"]
        if not isinstance(value, list) or len(value) != 2:
            raise ValueError("expected numerator and denominator limb arrays")
        numerator, denominator = map(limb_integer, value)
        if denominator <= 0 or gcd(numerator, denominator) != 1:
            raise ValueError("certificate margin must be a reduced fraction with a positive denominator")
        margin["value"] = str(Fraction(numerator, denominator))
    return certificate_bytes(certificate)


def approved_replay_bytes(raw, name):
    """Decode a released certificate and check its independently approved digest."""
    decoded = replay_bytes(raw, require_limbs=True)
    if hashlib.sha256(decoded).hexdigest() != APPROVED_SHA256[name]:
        raise ValueError(f"{name} differs from the approved certificate")
    return decoded
