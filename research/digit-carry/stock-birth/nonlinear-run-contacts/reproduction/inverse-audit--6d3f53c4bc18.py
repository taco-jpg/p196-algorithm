"""Exhaustive small-width independent original-integer inverse audit."""
from itertools import product
from p196_run_contact_1081 import raw, realize, step, inverse_f, inverse_g

seen=set(); count=0; witness=0
for M in range(2,8):
    for h in product(range(19), repeat=M//2):
        if h[0]==0: continue
        for center in (range(0,19,2) if M%2 else (None,)):
            q=h+(() if center is None else (center,))+h[::-1]
            n=realize(q); y=raw(step(n)); count+=1
            if y[0]==7 and all(v in (7,16) for v in y):
                seen.add((len(y)-M,y)); witness+=1
cases=0
for L in range(3,8):
    for h in product((7,16),repeat=L//2):
        if h[0]!=7:continue
        y=h+((16,) if L%2 else ())+h[::-1]
        for g,inv in ((0,inverse_f),(1,inverse_g)):
            assert ((g,y) in seen)==(inv(y) is not None),(g,y,inv(y))
            cases+=1
print(f'PASS {count} all admissible source raw rows widths 2..7, {witness} relevant output events, {cases} target/inverse-kind equivalences widths 3..7.')
