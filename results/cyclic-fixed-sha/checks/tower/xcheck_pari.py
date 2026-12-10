"""Cross-check msym11.py's modular symbols against PARI/GP's mseval (cypari2) at 600 random
points with denominators 5881, 3294173 and 2017183 = 7^3 * 5881.  Usage: python3 -I xcheck_pari.py DIR"""
import sys, random
sys.dont_write_bytecode = True
sys.path.insert(0, sys.argv[1])
import msym11
import cypari2
pari = cypari2.Pari()
pari('E=ellinit([0,-1,1,-10,-20]); [M,xpm]=msfromell(E,1);')
phi = list(map(int, open(sys.argv[1] + '/msym11_table.txt').read().split()))
rnd = random.Random(7)
pts = [(a, m) for m in (5881, 3294173, 2017183) for a in rnd.sample(range(1, m), 200)]
bad = sum(1 for a, m in pts
          if sum(c * x for c, x in zip(msym11.cf_form(a, m), phi)) != int(pari(f'10*mseval(M,xpm,[oo,{a}/{m}])')))
print('PARI cross-check points:', len(pts), 'mismatches:', bad)
sys.exit(1 if bad else 0)
