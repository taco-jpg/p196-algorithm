"""Exact local certificates; no finite seed, no Lean-kernel claim.
Original equations: lean/P196/FoldedCarryTransducer/Definitions.lean.
F=0, G=1. The representatives cover all integer columns.
"""
CYCLES = (
 (((0,9,18),(5,5),(9,0,18)),
  ((9,10,8),(14,10,14),(8,10,9)),
  ((0,18,9),(2,),(0,9,18)),
  ((10,9,8),(12,12),(9,10,8))),
 (((18,9,0),(13,13),(9,18,0)),
  ((9,8,10),(4,8,4),(10,8,9)),
  ((18,0,9),(16,),(18,9,0)),
  ((8,9,10),(6,6),(9,8,10))),
)
CLOCKS = (1,0,1,0)
SHIFTS = (0,1,0,0)
def q(row,i):
    a,c,b=row
    return a[i%3] if i<0 else c[i] if i<len(c) else b[i%3]
def state(row,g,i):
    lo=next(q(row,j)//10 for j in (i-1,i-2) if q(row,j)!=9)
    hi=next(q(row,j)//10 for j in (i,i+1) if q(row,j)!=9)
    delay=(q(row,i-1)+hi)%10 if g else -1
    return (g,lo,hi,delay,True)
def check_edge(row,nxt,g,shift):
    # Both tails are 3-periodic outside this interval. The first
    # and last 3 representatives and their carry neighborhoods
    # lie entirely in the corresponding periodic tails.
    for i in range(-6,len(row[1])+6):
        x=q(row,i)
        s=state(row,g,i);t=state(row,g,i+1)
        _,a,b,d,_=s;_,an,bn,dn,_=t
        assert 0<=x<=18 and 0<=bn<=1 and (x+bn)//10==b
        assert an==(x+a)//10 and dn==((x+bn)%10 if g else -1)
        y=(x+a)%10+(d if g else (x+bn)%10)
        assert y==q(nxt,i-shift)
    for body in (row[0],row[2]):
        assert any(x>9 for x in body) and 9 in body
for cycle in CYCLES:
    for t,(g,d) in enumerate(zip(CLOCKS,SHIFTS)):
        check_edge(cycle[t],cycle[(t+1)%4],g,d)
    assert sum(CLOCKS)==2 and sum(SHIFTS)==1
print("PASS: 8 exact local edges, including 2 last-to-first edges.")
print("Each cycle translates +1 pair per GFGF; +3 pairs per 12 clocks.")
print("No actual exterior or terminal is asserted; not a decimal seed.")
