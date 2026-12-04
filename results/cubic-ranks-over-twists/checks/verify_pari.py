import json
import sys
from cypari2 import Pari

p = Pari()
p.allocatemem(64 * 1024**2, silent=True)
p("H=subst(subst(polmodular(7),x,-32768),y,x); Q=nffactor(a^2-77,H)[,1]")
assert p("H==polclass(-539) && #Q==2 && liftall(Q[1]*Q[2])==H")
p("F=liftall(Q[1]); if(polcoeff(polcoeff(F,3,x),1,a)>0,F=liftall(Q[2]))")
assert p("polcoeff(polcoeff(F,3,x),1,a)<0")
p("mult(G)=valuation(subst(G,x,x+18)*Mod(1,19),x)")
actual = {
    "quartic_at_sqrt77_plus_1": int(p("mult(subst(F,a,1))")),
    "quartic_at_sqrt77_minus_1": int(p("mult(subst(F,a,-1))")),
    "product": int(p("mult(H)")),
}
with open(sys.argv[1]) as source:
    expected = json.load(source)
if expected != actual:
    sys.exit(f"multiplicity mismatch: expected {expected}, computed {actual}")
print(actual)
