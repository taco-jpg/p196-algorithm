from pathlib import Path
import json, hashlib
Q=[9,16,3,0,0,3,16,9]
N=99300070
def reverse(n): return int(str(n)[::-1])
def paired(n):
    d=[int(x) for x in str(n)[::-1]]
    return [a+b for a,b in zip(d,d[::-1])]
def forward(q):
    c=[0];d=[]
    for x in q:
        d.append((x+c[-1])%10);c.append((x+c[-1])//10)
    if c[-1]:d.append(c[-1])
    return {"source":q,"carries":c,"normalized_digits":d,"target":[a+b for a,b in zip(d,d[::-1])],"mode":"G" if c[-1] else "NG"}
def low_word(q):
    weights=[x%10+x//10 for x in q]
    adjacent=[{"index":i,"sum":weights[i]+weights[i+1],"pass":weights[i]+weights[i+1]<=9} for i in range(len(q)-1) if q[i]!=9 and q[i+1]!=9]
    nines=[]
    for i,x in enumerate(q):
        if x==9:
            ok=0<i<len(q)-1 and ((q[i-1]==q[i+1]==0) or (q[i-1]>=9 and q[i+1]>=9))
            nines.append({"index":i,"pass":ok})
    return {"head":q[0]>=10,"weights":weights,"adjacent":adjacent,"nines":nines,"pass":q[0]>=10 and all(x["pass"] for x in adjacent+nines)}
steps=[];values=[N]
for _ in range(3):
    step=forward(paired(values[-1]));values.append(values[-1]+reverse(values[-1]))
    assert step["target"]==paired(values[-1])
    steps.append(step)
assert paired(N)==Q and Q[:3]==[9,16,3] and Q[3]!=14
assert low_word(steps[0]["target"])["pass"]
assert [s["mode"] for s in steps]==["G","G","NG"]
assert str(values[-1])==str(values[-1])[::-1]
assert all(str(x)!=str(x)[::-1] for x in values[:-1])
result={"schema":"p196.FirstHit159.ExactFourthCoefficientBoundaryExample.v1","status":"COMPUTED_ARITHMETIC_ONLY_NOT_LEAN_VERIFIED","author":"/root/orbit_route","supplied_single_word":Q,"decimal_seed":N,"decimal_values":values,"complete_forward_steps":steps,"middle_low_growth_word":low_word(steps[0]["target"]),"candidate_implication_refuted_without_actual196":"Admissible growing q with prefix [9,16,3] and LowGrowthWord(nextColumns q) need not have q[3]=14.","actual196_membership":False,"actual196_first_hit_claim":False,"qualification":"A supplied complete canonical decimal example outside actual196. No broad enumeration, inverse search, parent proof or codec operation. It does not refute an implication retaining actual orbit196 hypotheses.","exact_checked_LowGrowthWord_source":{"blob":"d742cadc435b303da426166a4d9acf1fcaecc779","definition":"Actual196OneGrowthFirstHitWord.LowGrowthWord"},"native_invocations":0,"codec_invocations":0}
out=Path(__file__).with_name("fourth-coefficient-boundary.json")
out.write_text(json.dumps(result,indent=2)+"\n")
print(json.dumps({"values":values,"word":Q,"middle":steps[0]["target"],"modes":[s["mode"] for s in steps],"low_word":result["middle_low_growth_word"]["pass"]}))
