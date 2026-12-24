"""Audit only the supplied constant A-second transducer; no gap sampling or closure search."""
from pathlib import Path
import hashlib, json

ROOT=Path(__file__).parent
def digest(b): return hashlib.sha256(b).hexdigest()
def gitblob(b): return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
def no_step(v,s):
 x,y=s; out=[]
 for b in range(2):
  for z in range(2):
   matches=[a for a in range(19) if (a+x)//10==b and (a+z)//10==y and (a+x)%10+(a+z)%10==v]
   assert len(matches)<=1
   out += [(a,(b,z)) for a in matches]
 return out
def ov_step(v,s):
 prev,x,y=s; out=[]
 for b in range(2):
  for z in range(2):
   matches=[a for a in range(19) if (a+x)//10==b and (prev+z)//10==y and (a+x)%10+(prev+z)%10==v]
   assert len(matches)<=1
   out += [(a,(a,b,z)) for a in matches]
 return out
def paths(target,state,step,terminal=False):
 ps=[([],state)]
 for v in target:
  ps=[(w+[a],s2) for w,s in ps for a,s2 in step(v,s)]
 if terminal: ps=[(w,s) for w,s in ps if any((s[0]+z)//10==s[2] for z in range(2))]
 return ps
def normalized(ps): return sorted((tuple(w),tuple(s)) for w,s in ps)
def supplied(ps): return sorted((tuple(p["word"]),tuple(p["state"])) for p in ps)
data_path=ROOT/"zero_gap_a_second_transducer.json"
data_bytes=data_path.read_bytes(); d=json.loads(data_bytes)
np=paths([5,10,5],(0,0),no_step)
op=[([14]+w,s) for w,s in paths([10,5],(14,1,1),ov_step)]
assert normalized(np)==supplied(d["no_front"])
assert normalized(op)==supplied(d["overflow_front"])
assert all((10+z)//10!=0 for z in range(2))
live=[(w,s) for w,s in op if s!=(10,1,0)]
assert live==[([14,5,0],(0,0,0)),([14,14,0],(0,0,0)),([14,14,9],(9,1,1))]
for typ,step in [("no",no_step),("overflow",ov_step)]:
 for row in d["zero_graph"][typ]:
  actual=step(0,tuple(row["state"]))
  expected=[(p["label"],tuple(p["state"])) for p in row["edges"]]
  assert actual==expected
 for row in d["suffixes"][typ]:
  ps=paths([5,row["last"]],tuple(row["state"]),step,terminal=typ=="overflow")
  assert normalized(ps)==supplied(row["paths"])
exact=[
 [w for w,s in paths([5,10],(0,0),no_step)],
 [w for w,s in paths([5,15],(0,0),no_step)],
 [w for w,s in paths([5,10],(0,0,0),ov_step,True)],
 [w for w,s in paths([5,15],(0,0,0),ov_step,True)],
 [w for w,s in paths([5,10],(9,1,1),ov_step,True)],
 [w for w,s in paths([5,15],(9,1,1),ov_step,True)]
]
expected=[[[2,15]],[[2,17]],[[5,5],[5,14],[14,5],[14,14]],[[5,9]],[[14,5],[14,14]],[]]
assert exact==expected
files={}
for name in ["ZeroGapA.lean","ZeroGapAActual.lean","ZeroGapASecond.lean","zero_gap_a_second_transducer.json"]:
 b=(ROOT/name).read_bytes(); files[name]={"bytes":len(b),"sha256":digest(b),"git_blob":gitblob(b)}
a=(ROOT/"ZeroGapA.lean").read_text()
assert "theorem no_run" in a and "private theorem no_run" not in a
assert gitblob(a.replace("\ntheorem no_run", "\nprivate theorem no_run", 1).encode())=="7c0bcb86c2519eea573c94ba2e7e348c2c3c25a3"
report={
 "status":"SEMANTIC_REVIEW_PASS; Lean compilation and official replay pending",
 "files":files,
 "constant_table_checks":{"front_no":np,"front_overflow_in_order":op,"live_overflow_front":live,"terminal_suffix_lists_in_FastPred_order":exact,"supplied_json_mismatches":0,"fixed_gap_lengths_sampled":[]},
 "symbolic_findings":[
  "Both source10 and source15 variants keep every shifted-overflow branch. The (prev10,low1,high0) state is impossible even at an empty remaining suffix; dropping it is justified for all continuations.",
  "The live overflow zero state emits only0 after the dead10 branch is removed; the (9,1,1) state emits only9. Natural induction retains arbitrary gap length and m=0.",
  "Literal FastPred order is no-overflow first, then front[14,5,0], front[14,14,0], front[14,14,9]. Each terminal list matches its stated order.",
  "rowsZero has11 symbolic families; rowsEleven has3. The theorem is exact enumerator equality. compatible_mem is correctly only the necessary semantic direction, without a new converse assumption.",
  "ZeroGapAActual derives actual carry0 from next head11 before recovering previous-width fit; exact same q,L,m and actual nextColumns are passed to actual_longCompatible.",
  "Making ZeroGapA.no_run public changes visibility only; its inductive proof remains the existing zero-state loop.",
  "No full-word centre condition, ordinary ancestry bound, arbitrary-gap rank, or actual196 exclusion is asserted by these modules.",
  "This audit checked only the supplied constant transition/suffix table. No graph expansion, fixed-m census, Lean build, source edit, or ref mutation occurred."
 ],
 "endpoints":["Direct196Overflow.ZeroGapASecond.predecessors","Direct196Overflow.ZeroGapASecond.compatible_mem","Direct196Overflow.ZeroGapAActual.actual_pair_image"]
}
out=ROOT/"ZeroGapASecondActual_semantic_review.json"
out.write_text(json.dumps(report,indent=2)+"\n")
print(json.dumps({k:v for k,v in report.items() if k!="symbolic_findings"},indent=2))

