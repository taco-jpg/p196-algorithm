"""Untrusted all-parameter U18 proposal; finite checks are not a universal proof."""
from pathlib import Path
import json
def rows(r):
 k=8+2*r;p=10**k
 return [9290*p+1952,11881*p+2881,30701*p+21692,60313*p+32395,119636*p+63701,226996*p+700612,443003*p+1400234,8750071*10**(k-1)+1700578]
def check(r):
 xs=rows(r);ys=[xs[0]]
 for _ in range(7):ys.append(ys[-1]+int(str(ys[-1])[::-1]))
 ws=[len(str(x)) for x in ys]
 return dict(r=r,values=ys,formulas_match=xs==ys,growth=[int(ws[i+1]>ws[i]) for i in range(7)],first_palindrome=next((i for i,x in enumerate(ys) if str(x)==str(x)[::-1]),None),mod99=[x%99 for x in ys],widths=ws,width_bounds=all(20+6*r+i+11<=4*w and 2*w<=20+6*r+i+7 for i,w in enumerate(ws)))
out=dict(status="UNIVERSAL_LEAN_PROOF_PENDING_NO_PRE_U_ANCESTRY",checks=[check(r) for r in [0,1,2,3,10,50]])
Path(__file__).with_name("parametric_diagnostic.json").write_text(json.dumps(out,indent=2)+"\n")
print(json.dumps([{k:v for k,v in x.items() if k!="values"} for x in out["checks"]]))
