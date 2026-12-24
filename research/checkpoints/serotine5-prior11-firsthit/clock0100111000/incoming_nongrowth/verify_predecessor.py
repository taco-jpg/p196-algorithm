#!/usr/bin/env python3
"""One exact check of the supplied nongrowing predecessor and its two new steps."""
from pathlib import Path
import hashlib,json
ROOT=Path(__file__).resolve().parent
def reverse_integer(n):
    z=0
    while n:z=10*z+n%10;n//=10
    return z
def digits(n):return [n//10**i%10 for i in range(12)]
def columns(d):return [d[i]+d[11-i] for i in range(12)]
def carry_trace(q):
    c=[0]
    for x in q:c.append((x+c[-1])//10)
    return c
def main():
    assert not (ROOT/"verification.json").exists(),"No repeated initial-row check"
    spec_raw=(ROOT/"problem.json").read_bytes();p=json.loads(spec_raw)
    original=(ROOT.parent/"candidate_validation.json").read_bytes()
    assert hashlib.sha256(original).hexdigest()=="13d810db534d8ec8e0a33dc8a8ab0a081925bb2ab3132db6545a7edbec7d108e"
    old=json.loads(original)
    assert old["status"]=="PASS_UNBOUNDED_INTEGER_CANDIDATE_CHECK" and old["errors"]==[]
    n,m,z=map(int,[p["predecessor"],p["target"],p["shared_successor"]])
    dn,dm=digits(n),digits(m);qn,qm=columns(dn),columns(dm)
    cn,cm=carry_trace(qn),carry_trace(qm)
    checks={"predecessor_canonical_width12":10**11<=n<10**12 and dn[-1]>0,
      "target_canonical_width12":10**11<=m<10**12 and dm[-1]>0,
      "new_first_step":n+reverse_integer(n)==m,
      "new_second_step":m+reverse_integer(m)==z,
      "shared_original_time1":str(z)==old["values"][1],
      "predecessor_word":qn==p["predecessor_word"],
      "target_entire_word":qm==p["target_word"],
      "predecessor_carry_trace":cn==p["predecessor_carries"],
      "both_nongrowing":cn[-1]==cm[-1]==0,
      "both_initial_rows_nonpalindromic":reverse_integer(n)!=n and reverse_integer(m)!=m,
      "eleven_divisible":n%11==0,
      "first_digit_equations":all(dm[i]==qn[i]+cn[i]-10*cn[i+1] for i in range(12)),
      "second_digit_equations":all(z//10**i%10==qm[i]+cm[i]-10*cm[i+1] for i in range(12))}
    result={"schema":1,"status":"PASS_TWO_NEW_ORDINARY_STEPS" if all(checks.values()) else "FAIL",
      "checks":checks,"predecessor":str(n),"target":str(m),"shared_successor":str(z),
      "predecessor_mod11":n%11,"predecessor_columns":qn,"target_columns":qm,
      "predecessor_carries":cn,"target_carries":cm,
      "new_steps_checked":2,"old_downstream_steps_evaluated":0,"solver_calls":0,"native_lean_calls":0,
      "problem_sha256":hashlib.sha256(spec_raw).hexdigest(),"original_integer_receipt_sha256":hashlib.sha256(original).hexdigest(),
      "lean_verified":False}
    (ROOT/"verification.json").write_text(json.dumps(result,indent=2,sort_keys=True)+"\n")
    print(json.dumps(result))
if __name__=="__main__":main()
