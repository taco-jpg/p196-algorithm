from pathlib import Path
import json,hashlib
ROOT=Path(__file__).resolve().parents[1]
SRC=ROOT/"source_inputs/OuterElevenSevenPriorNongrowth.lean.txt"
b=SRC.read_bytes()
assert hashlib.sha256(b).hexdigest()=="f618453e5881e9ec0d432a003a3f24d268d64f3c5131df7956ed6b6455d401d6"
def inverse(output,low_in,high_out):
    return [{"coefficient":a,"low_in":low_in,"low_out":(a+low_in)//10,
             "high_in":h,"high_out":high_out,"emission":output}
            for a in range(19) for h in range(2)
            if (a+h)//10==high_out and (a+low_in)%10+(a+h)%10==output]
last0=inverse(11,0,0)
last1=inverse(7,0,1)
middle0=inverse(5,0,0)
middle1=inverse(13,0,1)
assert [(x["coefficient"],x["high_in"],x["low_out"]) for x in last0]==[(5,1,0)]
assert [(x["coefficient"],x["high_in"]) for x in last1]==[(13,1)]
assert [(x["coefficient"],x["high_in"],x["low_out"]) for x in middle0]==[(2,1,0)]
assert [(x["coefficient"],x["high_in"]) for x in middle1]==[(16,1)]
growth=[{"coefficient":a,"high_in":h,"terminal":1,"low_carry":a//10,"output_head":a%10+1}
        for a in range(19) for h in range(2) if (a+h)//10==1]
assert all(x["output_head"]<=10 for x in growth)
neutral=[x for x in growth if x["coefficient"]==9]
assert neutral==[{"coefficient":9,"high_in":1,"terminal":1,"low_carry":0,"output_head":10}]
to5=[x for x in growth if x["output_head"]==5]
assert {x["coefficient"] for x in to5}=={14}
assert not [x for x in to5 if x["coefficient"]<=10]
to2=[x for x in growth if x["output_head"]==2]
assert {x["coefficient"] for x in to2}=={11}
assert 11%2==1
report={"status":"PASS_BOUNDED_ARITHMETIC_SOURCE_REVIEW_NATIVE_PENDING",
"source_sha256":hashlib.sha256(b).hexdigest(),
"scope":"Exact bounded scalar obligations in the unchanged Lean source; no orbit enumeration, no native Lean acceptance, no new theorem claim.",
"bounds":"coefficients0..18 and carries0..1 from the original Admissible/carry_bounded APIs",
"last_inverse_outer":last0,"last_inverse_second":last1,
"middle_inverse_outer":middle0,"middle_inverse_second":middle1,
"growth_rows":growth,"neutral_nine_preserved":neutral,
"growth_to_head5":to5,"growth_to_head2":to2,
"width_one_exclusion":"Admissible center parity excludes the forced initial coefficient11 at L=1",
"accepted_dependency_reuse":"overflow_outer_two_second_le_eleven reused, not re-proved",
"remaining":"Actual strict Lean compile, same-object replay, complete imported type/axiom audit by owner95"}
out=Path(__file__).with_name("bounded_arithmetic_review.json")
out.write_text(json.dumps(report,indent=2)+"\n")
print(json.dumps({"status":report["status"],"growth_rows":len(growth),"checks":9,"report_sha256":hashlib.sha256(out.read_bytes()).hexdigest()}))
