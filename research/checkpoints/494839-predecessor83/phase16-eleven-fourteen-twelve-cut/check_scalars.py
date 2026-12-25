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
def inv(p,q,r,c):
    h3=(r+c)//10;h2=(q+h3)//10;h1=(p+h2)//10
    return 8+(8+h1)%10==17 and p%10+(p+h2)%10==11 and (q+p//10)%10+(q+h3)%10==14 and (r+(q+p//10)//10)%10+(r+c)%10==10
record('phase15_eleven_fourteen_ten_inverse',product(range(19),range(19),range(19),range(2)),inv,lambda p,q,r,c:(p,q,r,c)==(15,16,14,1))
record('phase15_one_one_twelve',product(range(19),range(2)),lambda s,c:(s+c)//10==1 and (s+1)%10+(s+c)%10==12,lambda s,c:(s,c)==(15,1))
record('phase14_seventeen_to_fifteen',product(range(19),range(2)),lambda p,c:(p+1)%10+(17+(p+c)//10)%10==15,lambda p,c:p in (7,16))
record('phase14_sixteen_domain',product((7,16),range(19),range(2)),lambda p,q,c:(q+(p+1)//10)%10+(p+(q+c)//10)%10==16,lambda p,q,c:q in (9,18))
record('phase14_fourteen_domain',product((9,18),range(19),range(2),range(2)),lambda p,q,l,c:(q+(p+l)//10)%10+(p+(q+c)//10)%10==14,lambda p,q,l,c:q in (4,5,14))
record('phase14_fifteen_last_nine',product((4,5,14),range(19),range(2),range(2)),lambda p,q,l,c:(q+(p+l)//10)%10+(p+(q+c)//10)%10==15,lambda p,q,l,c:(p,q,c)==(5,9,1))
result=dict(status='PASS_FINITE_SCALAR_DIAGNOSTIC_ONLY',lean_executed=False,cap_census_executed=False,records=records)
Path(__file__).with_name('SCALAR_DIAGNOSTIC.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result))
