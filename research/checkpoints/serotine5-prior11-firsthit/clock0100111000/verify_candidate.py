#!/usr/bin/env python3
"""Independent unbounded-integer check of the new candidate; no optimization."""
from pathlib import Path
import hashlib,json
ROOT=Path(__file__).resolve().parent
def reverse_integer(n):
    out=0
    while n:
        out=10*out+n%10
        n//=10
    return out
def actual_digits(n,width):return [n//10**i%10 for i in range(width)]
def main():
    assert not (ROOT/"candidate_validation.json").exists(),"Do not repeat the completed verification"
    spec_raw=(ROOT/"spec.json").read_bytes();spec=json.loads(spec_raw)
    raw=(ROOT/"candidate.json").read_bytes();candidate=json.loads(raw)
    assert candidate["spec_sha256"]==hashlib.sha256(spec_raw).hexdigest()
    widths=spec["widths"];values=[int(x) for x in candidate["values"]]
    assert len(values)==11 and len(candidate["digits"])==11 and len(candidate["carries"])==10
    errors=[]
    def check(condition,label):
        if not condition:errors.append(label)
    digits=[];sums=[];carries=[];pal=[]
    for t,(n,w) in enumerate(zip(values,widths)):
        line=actual_digits(n,w);digits.append(line)
        check(n>0,f"positive:{t}")
        check(len(str(n))==w,f"canonical_width:{t}")
        check(line[-1]>0 and all(0<=d<=9 for d in line),f"canonical_digits:{t}")
        check(sum(d*10**i for i,d in enumerate(line))==n,f"canonical_value:{t}")
        check(line==candidate["digits"][t],f"candidate_digits:{t}")
        sums.append([line[i]+line[w-1-i] for i in range(w)])
        pal.append(reverse_integer(n)==n)
    for t in range(10):
        n=values[t];w=widths[t];carry=[0];outputs=[]
        for i in range(w):
            column=digits[t][i]+digits[t][w-1-i]+carry[-1]
            outputs.append(column%10);carry.append(column//10)
        carries.append(carry)
        check(all(c in (0,1) for c in carry),f"actual_binary_carries:{t}")
        check(carry==candidate["carries"][t],f"candidate_carries:{t}")
        check(carry[-1]==spec["carry_clock"][t],f"terminal_carry:{t}")
        check(values[t+1]==n+reverse_integer(n),f"ordinary_reverse_add:{t}")
        check(outputs==digits[t+1][:w],f"actual_output_digits:{t}")
        check(widths[t+1]==w+carry[-1],f"growth_width:{t}")
        if carry[-1]:check(digits[t+1][w]==1,f"appended_one:{t}")
        for i in range(w):
            check(digits[t+1][i]==digits[t][i]+digits[t][w-1-i]+carry[i]-10*carry[i+1],
                  f"exact_carry_equation:{t}:{i}")
    for text_t,prefix in spec["paired_prefixes"].items():
        t=int(text_t)
        for i,allowed in enumerate(prefix):check(sums[t][i] in allowed,f"paired_prefix:{t}:{i}")
    for item in spec["additional_coefficients"]:
        t,i=item["time"],item["index"]
        check(sums[t][i]==item["value"],f"additional_coefficient:{t}:{i}")
    for item in spec["reflected_carry_cuts"]:
        t,k,i=item["time"],item["offset"],item["index"]
        check(widths[t]-k==i and carries[t][i]==item["value"],f"reflected_cut:{t}:{k}")
    check(pal[10],"terminal_palindrome")
    check(not any(pal[:10]),"no_earlier_palindrome")
    report={"schema":1,"status":"PASS_UNBOUNDED_INTEGER_CANDIDATE_CHECK" if not errors else "FAIL",
      "errors":errors,"seed":str(values[0]),"values":[str(n) for n in values],"widths":widths,
      "carry_clock":[c[-1] for c in carries],"paired_columns":sums,"actual_carries":carries,
      "palindrome_flags":pal,"candidate_sha256":hashlib.sha256(raw).hexdigest(),
      "spec_sha256":hashlib.sha256(spec_raw).hexdigest(),
      "verifier_sha256":hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
      "solver_calls":0,"old_control_evaluations":0,"lean_calls":0,"lean_verified":False,
      "scope":"One ordinary width12 control; no actual196 membership"}
    (ROOT/"candidate_validation.json").write_text(json.dumps(report,indent=2,sort_keys=True)+"\n")
    print(json.dumps({"status":report["status"],"seed":report["seed"],"values":report["values"],"errors":errors}))
if __name__=="__main__":main()
