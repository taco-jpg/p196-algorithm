"""Independent constant-state B-second review; no gap lengths or graphs sampled."""
from pathlib import Path
import hashlib,json
ROOT=Path(__file__).parent
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
def step(v,s):
 x,y=s;out=[]
 for b in range(2):
  for z in range(2):
   a=[a for a in range(19) if (a+x)//10==b and (a+z)//10==y and (a+x)%10+(a+z)%10==v]
   assert len(a)<=1
   out.extend((a0,(b,z)) for a0 in a)
 return out
def paths(vs,s):
 out=[([],s)]
 for v in vs:out=[(w+[a],s2) for w,s1 in out for a,s2 in step(v,s1)]
 return out
states=[(0,0),(0,1),(1,1),(1,0)]
edges=[[(4,(0,1))],[(9,(0,1)),(14,(1,1))],[(14,(1,0))],[(4,(0,0)),(9,(1,0))]]
suffixes=[[7,12],[17,12],[17,2],[7,2]]
for s,es,suffix in zip(states,edges,suffixes):
 assert step(9,s)==es
 assert [w for w,t in paths([15,5],s)]==[suffix]
assert paths([5,15],(0,0))==[([2,17],(1,1))]
assert all((a+1)%10+(14+z)%10!=15 for a in range(19) for z in range(2))
pins={"ZeroGapBActual.lean":"a7c8d8e6d3e1d7e53f594e863488e070820c9af6","ZeroGapBSecond.lean":"b4087714ae73dab16dc2ccabca151780de2453e0"}
files={}
for name,pin in pins.items():
 local=(ROOT/name).read_bytes()
 b=local if blob(local)==pin else local[:-1]
 assert blob(b)==pin
 files[name]={"git_blob":pin,"bytes":len(b),"sha256":sha(b),"local_extra_final_lf":len(local)-len(b)}
report={
 "status":"SEMANTIC_REVIEW_PASS; compilation and official replay pending",
 "files":files,
 "constant_checks":{"carry_states":states,"complete_nine_edges":edges,"suffixes":suffixes,"no_overflow_front":[2,17],"overflow_front_possible":False,"fixed_gap_lengths_sampled":[]},
 "findings":[
  "The four states and six labelled nine transitions are complete, in exact FastPred b,z order. The [15,5] suffix gives exactly the declared unique suffix at each state.",
  "The [5,15] front uniquely emits[2,17] to carry state(1,1). Its overflow branch is impossible: the next emitted target is at most14, whereas15 is required.",
  "no_run_eq uses natural induction with all four successor states. It retains every9-loop and4/14 switch for arbitrary m, including m=0.",
  "language_sound uses the existing verified SevenColumn.fastNoOverflowPred_mem only for the four constant tails and explicit noOK equations for each recursive edge.",
  "compatible constructs the reverse direction with NoOverflow.cons and language_sound. It does not infer global soundness merely from pred2 completeness.",
  "The language is prefix-local. Its suffix carries need not meet a complete-word centre; no ordinary realization or ancestry bound is asserted.",
  "BActual derives head11->actual carry0 before recovering previous-width fit from nextWidth. It then uses actual_longCompatible and the original B classification; no independent tail carry is assumed.",
  "No new graph, fixed-m census, build, source modification or ref change was performed."
 ],
 "endpoints":["Direct196Overflow.ZeroGapBActual.head_eleven_no_overflow","Direct196Overflow.ZeroGapBActual.actual_pair_image","Direct196Overflow.ZeroGapBSecond.predecessors","Direct196Overflow.ZeroGapBSecond.language_sound","Direct196Overflow.ZeroGapBSecond.compatible"]
}
(ROOT/"ZeroGapBSecondActual_semantic_review.json").write_text(json.dumps(report,indent=2)+"\n")
print(json.dumps(report,indent=2))

