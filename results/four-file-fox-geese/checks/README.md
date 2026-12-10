# Certificate format

Each line gives the reduced height, the two goose squares in increasing order, the fox square and a mask. Squares are numbered two per rank from the top, from left to right, starting at zero. The mask bit at position 4c + 2s + t records safety with auxiliary component c, survivor s and mover t. Left is 0 and Right is 1. The components in order are zero, negative over and the negative of the switch in the theorem.

The Python program checks moves using physical coordinates on boards through height 29. The C++17 program enumerates ordered rank gaps, files and legal directions independently. Either can check the same certificate. The C++ self-test plants a transition error to test the cover. Both programs read only the certificate. Reproduction needs Python 3, a C++17 compiler and a POSIX shell. The proof of the corner value is in the paper.

The cover proof referenced in the C++ source is given in the paper’s section on deleting pairs of ranks. The check enumerates representatives up to height 29.

## Six files

Run `sh check-six.sh` from this directory. It compiles three C++17 programs and uses xz to expand the run-length encoded masks. The decoder emits one row per nonzero mask in the form height, three goose squares in ascending order, fox square and mask. Squares are numbered three per rank from the top, left to right. A missing row represents zero. Each bit uses the same survivor and mover convention as for four files, with component 0 for zero and 1 for star.

The physical-board checker enumerates placements with all gaps at most nine. The rank-gap checker instead expands gaps of six and seven in shortened boards independently. Each checks 26,297,880 representatives carrying positive assertions. The former tests 91,260 physical goal placements (including repeated shortened descriptions), the latter 1,880 distinct starting comparisons. To exercise both rejection paths, run `sh check-six.sh --controls`. It adds a survival bit at a position with no legal survivor move, then independently removes a required starting position.

## Shallow boards

The final step runs `python3 thresholds.py`. It constructs the reachable graph of each physical comparison game on the small boards in the paper. For each player moving second it propagates forced losses from terminals. The same fox placements are tested again at the theorem's depth as positive controls.
