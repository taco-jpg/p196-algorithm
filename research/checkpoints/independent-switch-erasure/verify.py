"""Exact finite carry identities used by README, plus literal root checks.
No finite run is an all-time result. Run with Python 3, no dependencies.
"""
from itertools import product

def norm(w, p):
    out = []
    for x in w:
        p, d = divmod(x + p, 10)
        out.append(d)
    return out, p

WU = [5, 9, 13, 14, 5]
WV = [5, 14, 13, 9, 5]
Q = [11, 9, 7, 9, 11]
for p, r in product(range(2), repeat=2):
    for w in (WU, WV):
        a, b = norm(w, p)
        c, d = norm(w[::-1], r)
        assert b == d == 0
        assert [x+y for x,y in zip(a,c[::-1])] == [11+p,9,7,9,11+r]
    a, _ = norm(Q, p)
    c, _ = norm(Q[::-1], r)
    assert [x+y for x,y in zip(a,c[::-1])] == [2+p,9,16,9,2+r]
    assert [x+y for x,y in zip(a[1:],c[::-1])] == [1,17,17,1]
E = [[int(i in (0,2) and j in (0,1)) for j in range(4)] for i in range(4)]
assert [[sum(E[i][k]*E[k][j] for k in range(4)) for j in range(4)] for i in range(4)] == E

rows = [
    ('12328','71428','721777028','71428','71321'),
    ('24646','53846','542554156','53846','53642'),
    ('49282','18682','194009402','18682','18284'),
    ('97563','47363','398909893','47363','46578'),
    ('18512','78373','7797819786','83737','83157'),
    ('93651','52112','4677007764','21125','04738'),
]
# Fixed point of actual repeated block carry, not a length scan.
def addblock(x,y,c):
    c,d=divmod(int(x)+int(y[::-1])+c,10**len(x))
    return str(d).zfill(len(x)),c
for t, (A,U,B,V,C) in enumerate(rows[:-1]):
    cnew,c=addblock(C,A,0)
    vnew,cv=addblock(V,U,c)
    assert cv==c
    bnew,c=addblock(B,B,c)
    unew,cu=addblock(U,V,c)
    assert cu==c
    anew,c=addblock(A,C,c)
    if c:
        # Shift one digit into center using d W^j = rot(W)^j d.
        assert t==3 and c==1 and anew=='85127'
        anew=str(c)+anew
        d=anew[-1]
        assert unew[-1]==d
        anew,unew,bnew=anew[:-1],d+unew[:-1],d+bnew
    assert (anew,unew,bnew,vnew,cnew)==rows[t+1]
    assert A!=C[::-1]
assert rows[-1][0]!=rows[-1][-1][::-1]

# Row 4 follows for all j from multiplication of the exact K' blocks.
def mulblock(x,c):
    c,d=divmod(11*int(x)+c,10**len(x))
    return str(d).zfill(len(x)),c
assert mulblock('79211',0)==('71321',8)
assert mulblock('79220',8)==('71428',8)
assert mulblock('792888820',8)==('721777028',8)
assert 11*1120+8==12328
# Row 9 quotient assembly, with the single left-edge carry change.
assert mulblock('73158',0)==('04738',8)
assert mulblock('74647',8)==('21125',8)
assert mulblock('697909796',8)==('677007764',7)
assert mulblock('74647',7)==('21124',8)
assert 11*85137+7==936514 and 11*85137+8==936515
assert '5'+'21124'=='52112'+'4'
assert '5'+'21125'=='52112'+'5'

# Literal independently checkable decimal examples only.
def step(n): return n+int(str(n)[::-1])
def run(n,k):
    out=[n]
    for _ in range(k):out.append(step(out[-1]))
    return out
x=run(90549504000090005,9)
y=run(90594504000009005,9)
assert x[2]==556044544446539555 and y[2]==556539544446044555
assert x[3:]==y[3:] and x[3]==1111980188891980210
assert x[4]==1232872177702871321 and x[9]==93651467700776404738
for a in (x,y):
    assert all(str(n)!=str(n)[::-1] for n in a)
    assert ''.join('G' if len(str(v))>len(str(u)) else 'F' for u,v in zip(a,a[1:]))=='GFGFFFFGF'
print('PASS: finite carry identities and literal examples; no Lean or all-time claim')
