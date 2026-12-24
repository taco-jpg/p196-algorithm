#!/usr/bin/env python3
"""Verify only the supplied new initial row; reuse the saved original history."""
from pathlib import Path
import hashlib,json
ROOT=Path(__file__).resolve().parent
BASE=ROOT.parent
def reverse_integer(n):
    out=0
    while n:
        out=10*out+n%10;n//=10
    return out
def main():
    assert not (ROOT/"initial_transfer_verification.json").exists(),"No repeat"
    raw=(BASE/"candidate_validation.json").read_bytes()
    assert hashlib.sha256(raw).hexdigest()=="13d810db534d8ec8e0a33dc8a8ab0a081925bb2ab3132db6545a7edbec7d108e"
    old=json.loads(raw)
    assert old["status"]=="PASS_UNBOUNDED_INTEGER_CANDIDATE_CHECK" and old["errors"]==[]
    n=297909402934;digits=[n//10**i%10 for i in range(12)]
    q=[digits[i]+digits[11-i] for i in range(12)]
    successor=n+reverse_integer(n)
    checks={
      "positive_width12":n>0 and len(str(n))==12 and digits[-1]>0,
      "literal_mirror_transfer":n-int(old["seed"])==7*(10**8-10**3),
      "new_digits":digits[3]==2 and digits[8]==9,
      "same_paired_row0":q==old["paired_columns"][0],
      "same_first_successor":successor==int(old["values"][1])==737114312726,
      "new_seed_nonpalindrome":reverse_integer(n)!=n,
      "eleven_divisible":n%11==0
    }
    result={"schema":1,"status":"PASS_NEW_INITIAL_ROW_ONLY" if all(checks.values()) else "FAIL",
      "seed":str(n),"checks":checks,"new_digits":digits,"paired_row0":q,
      "first_successor":str(successor),"mod11":n%11,
      "original_integer_receipt_sha256":hashlib.sha256(raw).hexdigest(),
      "original_rows1_through10":"Reserved for the same-successor transport; not reevaluated here.",
      "solver_calls":0,"old_history_evaluations":0,"new_initial_rows_checked":1,
      "native_lean_calls":0,"lean_verified":False}
    (ROOT/"initial_transfer_verification.json").write_text(json.dumps(result,indent=2,sort_keys=True)+"\n")
    print(json.dumps(result))
if __name__=="__main__":main()
