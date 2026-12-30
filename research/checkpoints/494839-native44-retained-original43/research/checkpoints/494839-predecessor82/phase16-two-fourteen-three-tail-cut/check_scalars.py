"""Finite scalar diagnostic, not Lean acceptance or a cap census."""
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
            if not conclusion(*row): raise AssertionError((name,row))
    records.append(dict(lemma=name,tested=tested,premise_matches=matches,counterexamples=0))
def inverse(p,q,r,c):
    h3=(r+c)//10;h2=(q+h3)//10;h1=(p+h2)//10
    return (8+(8+h1)%10==17 and p%10+(p+h2)%10==2 and
            (q+p//10)%10+(q+h3)%10==14 and (r+(q+p//10)//10)%10+(r+c)%10==1)
record('phase15_two_fourteen_one_inverse',product(range(19),range(19),range(19),range(2)),
       inverse,lambda p,q,r,c:(p,q,r,c)==(11,6,10,1))
record('phase15_one_one_three',product(range(19),range(2)),
       lambda s,c:(s+c)//10==1 and (s+1)%10+(s+c)%10==3,
       lambda s,c:(s,c)==(11,0))
record('phase15_one_zero_three_twelve',product(range(19),range(2),(3,12)),
       lambda s,c,z:(s+c)//10==0 and (s+1)%10+(s+c)%10==z,
       lambda s,c,z:(z,s,c) in ((3,1,0),(12,5,1)))
record('phase15_zero_one_three_twelve',product(range(19),range(2),(3,12)),
       lambda s,c,z:(s+c)//10==1 and s%10+(s+c)%10==z,
       lambda s,c,z:(s,c) in ((11,1),(16,0)))
record('phase14_eleven_six_domain',product((3,12),range(19),range(2)),
       lambda p,q,c:(q+(p+1)//10)%10+(p+(q+c)//10)%10==6,
       lambda p,q,c:q in (3,12))
for name,previous,target,out in [('phase14_ten_domain',(3,12),10,(7,16)),
                                ('phase14_eleven_domain',(7,16),11,(4,13))]:
    record(name,product(previous,range(19),range(2),range(2)),
           lambda p,q,l,c:(q+(p+l)//10)%10+(p+(q+c)//10)%10==target,
           lambda p,q,l,c:q in out)
record('phase14_small_target_domain',product((4,13),range(19),range(2),range(2),(1,5)),
       lambda p,q,l,c,z:(q+(p+l)//10)%10+(p+(q+c)//10)%10==z,
       lambda p,q,l,c,z:z==5 and q in (1,10))
record('phase14_last_nine',product((1,10),range(19),range(2),range(2),(11,16)),
       lambda p,q,l,c,z:(q+(p+l)//10)%10+(p+(q+c)//10)%10==z,
       lambda p,q,l,c,z:(p,q,c,z)==(1,9,1,11))
result=dict(status='PASS_FINITE_SCALAR_DIAGNOSTIC_ONLY',lean_executed=False,cap_census_executed=False,records=records)
Path(__file__).with_name('SCALAR_DIAGNOSTIC.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result))
