"""Finite checks of new scalar statements; no cap census or Lean acceptance."""
from itertools import product
from pathlib import Path
import json
records=[]
def record(name,rows,premise,conclusion):
    tested=matches=0
    for row in rows:
        tested+=1
        if premise(*row):
            matches+=1
            if not conclusion(*row):raise AssertionError((name,row))
    records.append(dict(lemma=name,tested=tested,premise_matches=matches,counterexamples=0))
def digits(xs,c):
    out=[]
    for x in xs:out.append((x+c)%10);c=(x+c)//10
    return out
def clock0(xs,low,high):
    return tuple(x+y for x,y in zip(digits(xs,low),digits(xs[::-1],high)[::-1]))
record('phase15_eleven_five_ten_inverse',product(range(19),range(19),range(19),range(2)),
       lambda p,q,r,c:clock0([8,p,q,r],0,c)==(17,11,5,10),
       lambda p,q,r,c:(p,q,r,c)==(15,12,4,1))
record('phase15_zero_one_three',product(range(19),range(2)),
       lambda s,c:(s+c)//10==1 and s%10+(s+c)%10==3,
       lambda s,c:(s,c)==(11,1))
record('phase15_eleven_five_three_inverse',product(range(19),range(19),range(19),range(19),range(2)),
       lambda p,q,r,s,c:clock0([8,p,q,r,s],0,c)==(17,11,5,10,3),
       lambda p,q,r,s,c:(p,q,r,s,c)==(15,12,4,11,1))
record('phase14_twelve_domain',product(range(19),range(2)),
       lambda q,c:(q+1)%10+(16+(q+c)//10)%10==12,lambda q,c:q in (5,14))
record('phase14_four_inverse',product((5,14),range(19),range(2)),
       lambda q,r,c:(r+(q+1)//10)%10+(q+(r+c)//10)%10==4,
       lambda q,r,c:(q,r,c)==(14,9,0))
record('phase14_eleven_after_nine',product(range(19),range(2)),
       lambda s,c:(s+c)//10==0 and (s+1)%10+9==11,lambda s,c:s==1)
record('phase13_sixteen_fourteen_nine_one_inverse',product(range(19),range(19),range(19),range(19),range(2)),
       lambda p,q,r,s,c:clock0([8,p,q,r,s],1,c)==(17,16,14,9,1),
       lambda p,q,r,s,c:(p,q,r,s,c)==(8,7,4,10,1))
record('phase12_eight_domain',product((5,14),range(19),range(2)),
       lambda p,q,c:(q+p//10)%10+(p+(q+c)//10)%10==8,lambda p,q,c:q in (3,12))
record('phase12_seven_domain',product((3,12),range(19),range(2),range(2)),
       lambda p,q,l,c:(q+(p+l)//10)%10+(p+(q+c)//10)%10==7,lambda p,q,l,c:q in (4,13))
record('phase12_four_domain',product((4,13),range(19),range(2),range(2)),
       lambda p,q,l,c:(q+(p+l)//10)%10+(p+(q+c)//10)%10==4,
       lambda p,q,l,c:q==0 or(q==9 and c==1))
record('phase12_ten_corner',product((0,9),range(19),range(2),range(2)),
       lambda p,q,l,c:(p==0 or (q+c)//10==1) and (q+(p+l)//10)%10+(p+(q+c)//10)%10==10,
       lambda p,q,l,c:(p,q,c)==(0,9,1))
out=dict(status='PASS_FINITE_SCALAR_DIAGNOSTIC_ONLY',lean_executed=False,cap_census_executed=False,records=records)
Path(__file__).with_name('SCALAR_DIAGNOSTIC.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out))
