# Reads the output of run.sh and prints PASS or FAIL. The rules are at the top of run.sh.
/^k=/ {
  rows++; split($3, w, "="); n2 = w[2]
  if (!match($0, /degenerate=[0-9]+/)) bad = 1
  deg = substr($0, RSTART + 11, RLENGTH - 11)
  if (!match($0, /n1 of B1: [0-9]+/)) bad = 1
  cuts = substr($0, RSTART + 10, RLENGTH - 10)
  if (!match($0, /they hold [0-9]+/)) bad = 1
  least = substr($0, RSTART + 10, RLENGTH - 10)
  if (!match($0, /exactly n2: [0-9]+$/)) bad = 1
  hits = substr($0, RSTART + 12, RLENGTH - 12)
  if (deg != 0 || cuts + 0 == 0) bad = 1
  if (rows <= 3 && (hits != 0 || least + 0 <= n2 + 0)) bad = 1
  if (rows == 4 && hits + 0 == 0) bad = 1
}
END { if (rows != 4 || bad) { print "FAIL"; exit 1 } print "PASS" }
