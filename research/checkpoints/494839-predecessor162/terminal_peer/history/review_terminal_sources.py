#!/usr/bin/env python3
"""Exact saved-edge/source comparison only; never imports or calls the query."""
from pathlib import Path
from collections import Counter
import hashlib, json, re, time
ROOT=Path("/workspace/scratch/494839441414/frontier_terminal65_source_review")
def pin(b):
 return {"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest(),"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest()}
def read(p,expected):
 b=Path(p).read_bytes(); got=pin(b)
 if got!=expected: raise RuntimeError("immutable input differs: "+str(p))
 return b.decode()
def main():
 if (ROOT/"COMPARISON.json").exists(): raise RuntimeError("comparison output already exists")
 boundary=json.loads((ROOT/"REVIEW_BOUNDARY.json").read_text())
 started=time.monotonic()
 original={}
 for r in boundary["review_inputs"]:
  original[r["name"]]=read(r["path"],r["pin"])
 checks=Counter(); failures=[]
 def check(category,ok,detail):
  checks[category]+=1
  if not ok:failures.append({"category":category,"detail":detail})
 current=original["program"]
 old=original["prior_guarded_program"]
 delta=json.loads(original["guard_inverse"])
 for r in delta["regions"]:
  check("guard delta unique old",old.count(r["before"])==1,r)
  old=old.replace(r["before"],r["after"],1)
 check("complete guard inverse",old==original["prior_strict_program"],"guard and metadata only")
 repair=json.loads(original["strict_repair"])
 check("strict removal unique",old.count(repair["exact_removed_bytes"])==1,"strict directive")
 old=old.replace(repair["exact_removed_bytes"],"",1)
 check("complete parse repair",old==current,"all mathematical bytes unchanged")
 api=json.loads(original["api"])
 def decl(source,name):
  m=re.search(r"(?m)^(?:private )?(?:theorem|def) "+re.escape(name)+r"\b",source)
  if not m:raise RuntimeError("declaration absent "+name)
  tail=source[m.start():]
  stop=re.search(r"\n(?=(?:private )?(?:theorem|def) |/--|#print axioms|end )",tail[1:])
  return (tail[:stop.start()+1] if stop else tail).rstrip()
 current_decl=decl(original["companion"],"caps_three_extra_prefix78")
 prior_decl=decl(original["PersistentThirdColumnSupport"],"caps_three_extra_prefix")
 check("current full actual API",current_decl==api["own_complete_declaration"]["full"],"complete theorem")
 check("prior full actual API",prior_decl==api["previous_complete_declaration"]["full"],"complete theorem")
 restored=current_decl.replace("caps_three_extra_prefix78","caps_three_extra_prefix").replace("s≤78","s≤52").replace("ActualPrefixLateForward.caps_window_partial_edge78","caps_window_partial_edge")
 check("complete actual theorem inverse",restored==prior_decl,"only theorem name/range/three supplier calls")
 for r in api["called_complete_declarations"]:
  sources=[v for n,v in original.items() if pin(v.encode())==r["source"]]
  check("full called declaration present",len(sources)==1 and r["full"] in sources[0],r["qualified_name"])
  for field in ["full","type","body"]:
   check("called declaration field pin",pin((r[field]+"\n").encode())==r[field+"_pin"],r["qualified_name"]+"."+field)
 check("same actual carry namespace","open ExceptionalPrefix PrefixWindow45 JointChargeSupport" in original["companion"],"highCarry visibility")
 check("only three late supplier calls",current_decl.count("ActualPrefixLateForward.caps_window_partial_edge78")==3,"n+1,n+2,n+3")
 check("no profile assumption in program","const guard=(_t,_i)=>true;" in current and "middle_guards:null" in current,"guard true")
 check("terminal freedom","terminal65_no_outgoing_condition" in current and "if(t===65)break;" in current,"no outgoing65 query")
 check("interrupt before memo write",current.index("m.set(k,{")>current.index("if(future(t+1,j,u.x,u.y,u.z))"),"partial negatives not cached")
 flat=json.loads(original["flat"]); left=json.loads(original["leftRows"]); third=json.loads(original["third"])
 spec=original["Spec"]
 literal=spec.split("def leftRows : List (List Nat) := ",1)[1].split("\ndef leftRow",1)[0].strip()
 check("leftRows complete Spec literal",json.loads(literal)==left,"all160 original values")
 stages=[s for s in flat["source_stages"] if 53<=s["phase"]<=65]
 check("exact13 unique stages",len(stages)==13 and [s["phase"] for s in stages]==list(range(53,66)),"53..65")
 by={s["phase"]:s for s in stages}
 def norm(xs,c):
  digits=[]
  for x in xs:
   digits.append((x+c)%10);c=(x+c)//10
  return digits,c
 def leftrow(t):return left[t%8]
 def cut(t):return (t+3)//4
 def low(t,j):
  r=leftrow(t);c=norm(r+r,0)[1]
  return norm(r[:j%20],c)[1]
 def high(t,j):
  r=leftrow(t);rev=r[::-1];c=norm(rev+rev,0)[1]
  return norm(r[j%20:][::-1],c)[1]
 def highdigit(t,j):return (leftrow(t)[j%20]+high(t,j+1))%10
 def advance(t):return int(t%4==0)
 def raw(t,p,c):
  lo=norm(p,low(t,cut(t)))[0]
  hi=norm(p[::-1],c)[0][::-1]
  return [lo[i]+(hi[i] if t%2 else (highdigit(t,cut(t)+19) if i==0 else hi[i-1])) for i in range(len(p))]
 def head_domain(t):
  ex={25:[6,8],26:[12,17],27:[9,14],45:[4,9]}
  return ex.get(t%80,[leftrow(t)[cut(t)%20]])
 primitive_records=[]; stage_summaries=[]
 for t in range(53,66):
  s=by[t];n=4-(t-53)//4
  check("stage distinct exact length",len(set(map(tuple,s["states"])))==len(s["states"]) and all(len(p)==n for p in s["states"]),t)
  for b in [0,80,160]:
   check("actual headDomain normalized",head_domain(b+t)==head_domain(t),(b,t))
  for i,p in enumerate(s["states"]):
   check("source entries and necessary head",all(isinstance(x,int) and 0<=x<=18 for x in p) and p[0] in head_domain(t),(t,i))
  if t==65:continue
  dest=by[t+1]; lookup={tuple(p):i for i,p in enumerate(dest["states"])}
  edges={}
  for e in dest["edges"]:
   i,c,j=e
   check("edge coordinates",0<=i<len(s["states"]) and c in [0,1] and 0<=j<len(dest["states"]),[t,e])
   check("unique carry edge",(i,c) not in edges,[t,e]);edges[i,c]=j
  tally=Counter()
  for i,p in enumerate(s["states"]):
   for c in [0,1]:
    out=raw(t,p,c);adv=advance(t);q=out[adv:]
    physical=(t<240 and len(p)>0 and all(x<=18 for x in p) and all(x<=18 for x in q) and c<=1 and norm(p[::-1],c)[1]==high(t,cut(t)) and (not adv or out[0]==leftrow((t+1)%240)[cut(t)%20]))
    head_ok=bool(q) and q[0] in head_domain(t+1)
    should=physical and head_ok
    j=edges.get((i,c))
    exact=j is not None and dest["states"][j]==q
    check("complete exact primitive plus head edge",should==exact,{"phase":t,"i":i,"carry":c,"raw":out,"target":q,"physical":physical,"head":head_ok,"saved_target":j})
    if j is not None:check("saved edge target exact",dest["states"][j]==q,{"phase":t,"i":i,"carry":c,"j":j})
    reason="saved" if exact else "physical_rejection" if not physical else "head_rejection" if not head_ok else "MISSING_VALID_EDGE"
    tally[reason]+=1
    primitive_records.append({"phase":t,"source_index":i,"carry":c,"raw":out,"target":q,"physical":physical,"head_ok":head_ok,"saved_target":j,"reason":reason})
  stage_summaries.append({"phase":t,"source_rows":len(s["states"]),"carry_cases":2*len(s["states"]),"saved_edges":len(edges),"classification":dict(tally)})
 check("exact terminal65 base",by[65]["states"]==[[5]],"terminal5")
 end=[s for s in third["levels"] if s["phase"]==53]
 check("original terminal bucket count",len(end)==1 and len(end[0]["entries"])==208,"208buckets")
 roots=[]
 for row in end[0]["entries"]:
  i,x,y,v,p,w=row
  check("original terminal complete positive",0<=i<len(by[53]["states"]) and 0<=x<19 and 0<=y<19 and 0<v<2**19 and v==p and w==0,row)
  roots.extend([[i,x,y,z] for z in range(19) if v&(1<<z)])
 check("exact219 distinct original terminals",len(roots)==219 and len(set(map(tuple,roots)))==219,"no new roots")
 output={"schema":"p196-terminal65-independent-source-and-primitive-comparison-v1","status":"PASS" if not failures else "BLOCKED","boundary":pin((ROOT/"REVIEW_BOUNDARY.json").read_bytes()),"reviewer_utility":pin(Path(__file__).read_bytes()),"inputs":[{"name":n,"pin":pin(t.encode())}for n,t in original.items()],"checks":dict(checks),"check_count":sum(checks.values()),"failure_count":len(failures),"failures":failures,"primitive_scope":{"source_phases":[53,64],"source_rows":sum(len(by[t]["states"])for t in range(53,65)),"carry_cases":len(primitive_records),"guard":"Exact Spec partialEdgeB on the deterministic output, plus unconditional HeadDomains.headDomain(t+1) only.","no_forward_search":True,"no_extras_enumeration":True},"stage_summaries":stage_summaries,"primitive_records":primitive_records,"roots":sorted(roots),"elapsed_seconds":time.monotonic()-started,"terminal_query_invocations":0,"old_query_replays":0,"Lean_invocations":0}
 (ROOT/"COMPARISON.json").write_text(json.dumps(output,indent=2)+"\n")
 print(json.dumps({"status":output["status"],"checks":output["check_count"],"failure_count":len(failures),"first_failures":failures[:3],"rows":output["primitive_scope"]["source_rows"],"carry_cases":len(primitive_records),"stages":stage_summaries,"elapsed":output["elapsed_seconds"]}))
 if failures:raise SystemExit(1)
if __name__=="__main__":main()
