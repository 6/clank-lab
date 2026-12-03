"""Reconstruct all finite witnesses used in the two dimension proofs."""

import pair
import pair_witness
import seed
import strands
import support
import thresholds
import triple
import triple_witness


def main():
    if not __debug__:
        raise SystemExit("Use Python without optimization so every arithmetic check runs")
    strands.check()
    certificates = []
    for degree, residue in ((3, 60469), (4, 49347)):
        cert = pair_witness.certificate(degree)
        if cert["joint_det"] != residue:
            raise ValueError(f"Unexpected degree-{degree} pair determinant")
        pair.verify(cert, degree, False)
        certificates.append(cert)
    support.check_supports(None)
    support.check_pair(pair, certificates)
    support.check_triple(triple_witness)
    witness = triple_witness.certificate()
    triple.check(witness, False)
    seed.check()
    thresholds.check()


if __name__ == "__main__":
    main()
