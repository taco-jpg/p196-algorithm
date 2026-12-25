from pathlib import Path
from itertools import product
import hashlib,json,time
r=Path(__file__).parent;started=time.monotonic();checks=[]
def run(name,values,premise,conclusion):
    tested=matches=0
    for a in values:
        tested+=1
        if premise(*a):
            matches+=1
            assert conclusion(*a),(name,a)
    checks.append(dict(name=name,tested=tested,matches=matches,status='PASS'))
def stationary(q,low,high):
    lo=[];hi=[]
    for x in q:lo.append((x+low)%10);low=(x+low)//10
    for x in reversed(q):hi.append((x+high)%10);high=(x+high)//10
    return [x+y for x,y in zip(lo,reversed(hi))]
run('phase15_eleven_fourteen_one_inverse',product(range(19),range(19),range(19),range(2)),
    lambda p,q,s,c:stationary([8,p,q,s],0,c)==[17,11,14,1],
    lambda p,q,s,c:(p,q,s,c)==(15,16,10,0))
run('phase14_sixteen_forces_eighteen',product(range(19),range(2)),
    lambda q,c:(q+1)%10+(16+(q+c)//10)%10==16,lambda q,c:q==18)
run('phase14_ten_domain',product(range(19),range(2)),
    lambda q,c:(q+1)%10+(18+(q+c)//10)%10==10,lambda q,c:q in (1,10))
run('phase13_sixteen_eighteen_pair',product(range(19),range(19),range(19),range(2),(1,10)),
    lambda p,q,s,c,z:stationary([8,p,q,s],1,c)==[17,16,18,z],
    lambda p,q,s,c,z:p==8 and q==9 and (z,s,c) in ((1,0,1),(10,5,0)))
run('phase12_nine_domain',product((3,12),range(19),range(2),range(2)),
    lambda p,q,l,c:(q+(p+l)//10)%10+(p+(q+c)//10)%10==9,
    lambda p,q,l,c:q in (6,15))
run('phase12_zero_five_corner',product((6,15),range(19),range(2),range(2),(0,5)),
    lambda p,q,l,c,z:(q+(p+l)//10)%10+(p+(q+c)//10)%10==z,
    lambda p,q,l,c,z:(z,p,q,c)==(5,15,9,0))
out=dict(status='PASS_FINITE_SCALAR_FORMULA_DIAGNOSTIC_ONLY',lean_executed=False,
    cap_census=False,source_sha256=hashlib.sha256((r/'SCALARS.lean').read_bytes()).hexdigest(),
    elapsed_seconds=time.monotonic()-started,checks=checks)
(r/'SCALAR_DIAGNOSTIC.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out))
