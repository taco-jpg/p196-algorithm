#!/usr/bin/env python3
"""Extract the already-reviewed negative terminal closure; no transition arithmetic."""
import collections
import hashlib
import json
import pathlib
import time

ROOT=pathlib.Path("/workspace/scratch/494839441414")
OUT=ROOT/"frontier_terminal65_negative_certificate"
INPUTS={
 "result":(ROOT/"root_third_terminal65_execution/RESULT_DATA.json",{"git_blob":"40ec074f5705101cd743dfc6f6fa448c062cd4d9","bytes":354858,"sha256":"550a7ddce0a2fbb9049d8ed47d692d17d626174818cd6e4691d418ff5d6d858a"}),
 "lineage":(OUT/"STATE_LINEAGE.json",{"git_blob":"0ee5e941404e492c41f3ba423bd3921051a8c950","bytes":342212,"sha256":"76493900fa9774094cf53eb968bfa180a6edc3c26dec5e2ceffe20d32ed19417"}),
 "edges":(OUT/"RECORDED_EDGES.json",{"git_blob":"a94f5e00a8a83366fb1b7f369b377c681149d26d","bytes":765421,"sha256":"f8d154d1d438b25c0bf5655652b7adace2e81cc6c0907d7d37af4b79465c14e5"}),
 "comparison":(OUT/"DATA_REVIEW.json",{"git_blob":"d4b1ccccb17f433afe42cf0148b64d93a7a1a61f","bytes":5250,"sha256":"2636f2cff33ddf81fc56ac7da76778b930eb64eb0e435fb99fa6909de89568de"})
}
def pin(raw):
 return {"git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest(),"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest()}
def encode(value):
 return (json.dumps(value,separators=(",",":"),ensure_ascii=False)+"\n").encode()
def main():
 started=time.monotonic()
 source_pin=pin(pathlib.Path(__file__).read_bytes())
 boundary_raw=(OUT/"EXTRACTION_BOUNDARY.json").read_bytes()
 boundary=json.loads(boundary_raw)
 assert boundary["source"]==source_pin
 assert boundary["status"]=="SAVED_REFERENCE_EXTRACTION_ONLY"
 values={}
 for name,(path,expected) in INPUTS.items():
  raw=path.read_bytes()
  assert pin(raw)==expected,(name,"full identity")
  values[name]=json.loads(raw)
 marker={"schema":"p196-terminal65-negative-extraction-started-v1","source":source_pin,"boundary":pin(boundary_raw),"inputs":{k:p for k,(_,p) in INPUTS.items()},"feasibility_calls":0,"transition_arithmetic_calls":0}
 with (OUT/"EXTRACTION_STARTED.json").open("xb") as f:
  f.write(encode(marker))
 result,lineage,edges,comparison=[values[k] for k in ("result","lineage","edges","comparison")]
 assert result["counts"]["dead_roots"]==218 and result["counts"]["unknown_roots"]==0
 assert comparison["status"]=="PASS" and comparison["check_count"]==108022
 assert lineage["columns"]==["phase","source_record","base_index","x","y","z","live","chosen_eta","full_prefix"]
 assert edges["columns"]==["phase","source_record","eta","base_carry","base_target_index","target_key","full_target","physical_ok","head_ok"]
 states={(r[0],r[1]):r for r in lineage["records"]}
 by_key={(r[0],*r[2:6]):(r[0],r[1]) for r in lineage["records"]}
 assert len(states)==len(by_key)==8227
 edge_by={}
 for index,e in enumerate(edges["records"]):
  assert (e[0],e[1],e[2]) not in edge_by
  edge_by[e[0],e[1],e[2]]=(index,e)
 roots=[r["root"] for r in result["roots"] if r["feasible"] is False]
 assert len(roots)==218
 initial_ids=[by_key[(53,*r)] for r in roots]
 reached=set(initial_ids)
 queue=collections.deque(initial_ids)
 obligations=[]
 while queue:
  assert time.monotonic()-started<60,"extraction wall bound"
  sid=queue.popleft()
  state=states[sid]
  assert state[6]==0 and 53<=sid[0]<65
  for eta in (0,1):
   edge_index,e=edge_by[sid[0],sid[1],eta]
   assert e[2]==eta
   if e[7] and e[8]:
    assert e[4] is not None and e[5] is not None
    target=by_key[(sid[0]+1,*e[5])]
    dst=states[target]
    assert dst[6]==0 and dst[8]==e[6]
    obligations.append((sid,eta,edge_index,target,None))
    if target not in reached:
     reached.add(target)
     queue.append(target)
   else:
    assert e[4] is None and e[5] is None
    obligations.append((sid,eta,edge_index,None,{"physical":bool(e[7]),"head":bool(e[8])}))
 assert len(obligations)==2*len(reached)
 levels=[]
 row_index={}
 for s in range(53,66):
  members=sorted((sid for sid in reached if sid[0]==s),key=lambda sid:tuple(states[sid][8]))
  aliases={}
  for sid in members:
   aliases.setdefault(tuple(states[sid][8]),[]).append(sid)
  rows=sorted(aliases)
  depth=7-sum(1 for t in range(53,s) if t%4==0)
  assert all(len(q)==depth and all(0<=x<=18 for x in q) for q in rows)
  nodes=[]
  for index,row in enumerate(rows):
   ids=aliases[row]
   assert all(states[sid][6]==0 for sid in ids)
   for sid in ids: row_index[sid]=index
   nodes.append({"row_index":index,"original_memo_records":[sid[1] for sid in ids],"original_keys":[states[sid][2:6] for sid in ids]})
  levels.append({"phase":s,"depth":depth,"rows":[list(q) for q in rows],"nodes":nodes,"original_state_count":len(members)})
 assert not levels[-1]["rows"]
 assert [105,11,16,8] not in roots
 branches=[]
 for sid,eta,edge_index,target,rejection in sorted(obligations,key=lambda r:(r[0],r[1])):
  branches.append({"phase":sid[0],"source_row":row_index[sid],"source_record":sid[1],"eta":eta,"recorded_edge":edge_index,
    "target_row":None if target is None else row_index[target],"target_record":None if target is None else target[1],"rejection":rejection})
 initial=[{"key":key,"original_memo_record":sid[1],"row_index":row_index[sid]} for key,sid in zip(roots,initial_ids)]
 assert len({x["row_index"] for x in initial})==218
 counts={"initial_keys":218,"reachable_original_states":len(reached),"physical_rows":sum(len(l["rows"]) for l in levels),
  "edge_obligations":len(branches),"retained_links":sum(b["target_row"] is not None for b in branches),
  "rejected_alternatives":sum(b["target_row"] is None for b in branches),
  "unreachable_negative_records":sum(r[6]==0 for r in lineage["records"])-len(reached),
  "positive_records_selected":0,"terminal65_rows":0}
 data={"schema":"p196-terminal65-negative-prefix-closure-v1","status":"SAVED_NEGATIVE_CLOSURE_FINITE_NOT_INVOKED",
  "inputs":{k:p for k,(_,p) in INPUTS.items()},"phase_interval":[53,65],"initial":initial,"levels":levels,"branches":branches,"counts":counts,
  "positive_exclusion":{"original_key":[105,11,16,8],"reason":"Recorded positive continuation remains outside the negative certificate."},
  "finite_obligation":"Every distinct source row must be checked for both Fin2 carries against full partialEdgeB and unconditional headGuard; saved absence is not a proof premise.",
  "query_calls":0,"transition_arithmetic_calls":0,"Lean_invocations":0}
 raw=encode(data)
 assert len(raw)<=16*1024*1024
 with (OUT/"NEGATIVE_CLOSURE.json").open("xb") as f:f.write(raw)
 receipt={"schema":"p196-terminal65-negative-extraction-receipt-v1","status":"COMPLETE","source":source_pin,"boundary":pin(boundary_raw),
  "started":pin((OUT/"EXTRACTION_STARTED.json").read_bytes()),"result":pin(raw),"counts":counts,
  "elapsed_seconds":time.monotonic()-started,"query_calls":0,"transition_arithmetic_calls":0,"Lean_invocations":0}
 with (OUT/"EXTRACTION_RECEIPT.json").open("xb") as f:f.write(encode(receipt))
 print(json.dumps(receipt))
if __name__=="__main__":
 main()
