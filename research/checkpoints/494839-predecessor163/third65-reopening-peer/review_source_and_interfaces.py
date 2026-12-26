#!/usr/bin/env python3
"""Static source and exact saved-interface review. Never import or call a query."""
import collections
import hashlib
import json
import pathlib
import re
import time
ROOT=pathlib.Path("/workspace/scratch/494839441414")
OUT=ROOT/"frontier_third65_reopening_source_review"
BASE=ROOT/"root_third65_reopening_preparation"
def pin(raw):
 return {"git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest(),"bytes":len(raw),"sha256":"".join(hashlib.sha256(raw).hexdigest())}
def write(name,value):
 raw=(json.dumps(value,separators=(",",":"),ensure_ascii=False)+"\n").encode()
 (OUT/name).write_bytes(raw)
 return pin(raw)
def blocks(text):
 ans={}
 for m in re.finditer(r"\bfunction\s+([A-Za-z][A-Za-z0-9_]*)\s*\(",text):
  name=m.group(1)
  if name in ("reopenThirdColumnTo65","persistentThirdColumn","extendThirdTerminalsTo65"):continue
  start=text.find("{",m.end())
  depth=0;i=start;quote=None;line=False;block=False;escape=False
  while i<len(text):
   ch=text[i];n=text[i+1] if i+1<len(text) else ""
   if line:
    if ch=="\n":line=False
   elif block:
    if ch=="*" and n=="/":block=False;i+=1
   elif quote:
    if escape:escape=False
    elif ch=="\\":escape=True
    elif ch==quote:quote=None
   elif ch=="/" and n=="/":line=True;i+=1
   elif ch=="/" and n=="*":block=True;i+=1
   elif ch in ("'",'"',"`"):quote=ch
   elif ch=="{":depth+=1
   elif ch=="}":
    depth-=1
    if depth==0:
     ans[name]=text[m.start():i+1];break
   i+=1
  assert name in ans,name
 return ans
def main():
 started=time.monotonic();checks=collections.Counter()
 def ck(value,label):
  checks[label]+=1
  if not value:raise AssertionError(label)
 source=(BASE/"reopen_third_column_to65.js").read_bytes()
 boundary_raw=(BASE/"BOUNDARY.json").read_bytes();boundary=json.loads(boundary_raw)
 ck(pin(source)==boundary["program"],"current full source identity")
 ck(pin(source)["git_blob"]=="d92540e70b164ebc254214ad847854451a53ef7d","reviewed source")
 ck(pin(boundary_raw)["git_blob"]=="0636ec5c9eeb3b36defd58438db9be32f6415434","reviewed boundary")
 ck(boundary["source_function_invocations"]==0 and boundary["old_query_replays"]==0,"uninvoked boundary")
 inp={};input_records=[]
 for spec in boundary["inputs"]:
  raw=pathlib.Path(spec["path"]).read_bytes();ck(pin(raw)==spec["pin"],"ten complete input identities")
  value=json.loads(raw);inp[spec["argument"]]=value[spec["json_field"]] if spec["json_field"] else value
  input_records.append(spec)
 ck(list(inp)==["flat","leftRows","firstBase","firstDelta","twoBase","twoDelta","thirdBase","thirdDelta","lateBase","projection"],"exact ten argument order")
 stages={s["phase"]:s for s in inp["flat"] if 22<=s["phase"]<=65}
 ck(set(stages)==set(range(22,66)),"all44 indexed stages")
 out={}
 for t,s in stages.items():
  depth=12-((t-1)//4-5)
  ck(bool(s["states"]),"nonempty saved stage")
  for q in s["states"]:ck(len(q)==depth and all(type(x)==int and 0<=x<=18 for x in q),"natural indexed prefix")
  if t==22:continue
  m={}
  for e in s["edges"]:
   ck(len(e)==3,"base edge shape");i,c,j=e
   ck(type(i)==type(c)==type(j)==int and 0<=i<len(stages[t-1]["states"]) and c in (0,1) and 0<=j<len(s["states"]),"base edge bounds")
   ck((i,c) not in m,"deterministic base edge");m[i,c]=j
  out[t-1]=m
 ck(len(stages[53]["states"])==143 and len(set(map(tuple,stages[53]["states"])))==86,"phase53 alias indices preserved")
 ck(all(len(s["states"])==len(set(map(tuple,s["states"]))) for t,s in stages.items() if t>53),"late index uniqueness")
 mask=(1<<19)-1
 def masks(v,l,w=0):
  return all(type(x)==int and 0<=x<=mask for x in (v,l,w)) and l&v==l and w&l==w
 one={}
 for l in inp["firstBase"]["levels"]:
  t=l["phase"];ck(t not in one and 22<=t<=53,"one exact phase")
  ck(len(l["visited"])==len(l["live"])==len(stages[t]["states"]),"one row dimensions")
  for v,p in zip(l["visited"],l["live"]):ck(masks(v,p),"one mask subsets")
  one[t]=[l["visited"].copy(),l["live"].copy()]
 ck(set(one)==set(range(22,54)),"one phase coverage")
 ck({l["phase"] for l in inp["firstDelta"]["memo_extension"]}==set(range(22,54)),"one delta phases")
 for l in inp["firstDelta"]["memo_extension"]:
  v,p=one[l["phase"]];ck(len(v)==len(l["visited_added"])==len(l["live_added"]),"one delta dimensions")
  for i,(a,b) in enumerate(zip(l["visited_added"],l["live_added"])):
   ck(masks(a,b) and v[i]&a==0,"one delta disjoint");v[i]|=a;p[i]|=b
 one_count=sum(v.bit_count() for vs,_ in one.values() for v in vs)
 ck(one_count==124289,"one total")
 def load_pair_or_triple(base,delta,width):
  dest={t:{} for t in range(22,54)}
  for levels,extension in ((base,False),(delta,True)):
   ck(len(levels)==32 and {l["phase"] for l in levels}==set(dest),"inherited exact32 phases")
   for l in levels:
    t=l["phase"];seen=set()
    for row in l["entries"]:
     ck(len(row)==width+3,"mask record width")
     key=tuple(row[:width]);v,p,w=row[width:]
     ck(key not in seen and 0<=key[0]<len(stages[t]["states"]) and all(type(x)==int and 0<=x<=18 for x in key[1:]),"mask source coordinates")
     seen.add(key);ck(masks(v,p,w),"mask subsets")
     prior=dest[t].get(key,(0,0,0))
     ck(prior[0]&v==0 if extension else key not in dest[t],"disjoint base delta")
     dest[t][key]=(prior[0]|v,prior[1]|p,prior[2]|w)
  return dest
 two=load_pair_or_triple(inp["twoBase"]["levels"],inp["twoDelta"]["memo_extension"],2)
 third=load_pair_or_triple(inp["thirdBase"]["levels"],inp["thirdDelta"]["memo_extension"],3)
 ck(sum(v.bit_count() for m in two.values() for v,_,_ in m.values())==38020,"two total")
 ck(sum(v.bit_count() for m in third.values() for v,_,_ in m.values())==75390,"third total")
 ck(sum((v&~p).bit_count() for m in third.values() for v,p,_ in m.values())==67893,"third negative total")
 forced_counts=[]
 for name,width in (("twoBase",2),("thirdBase",3)):
  levels=inp[name]["forced_levels"];ck(len(levels)==3 and {l["phase"] for l in levels}=={22,23,24},"forced phases")
  count=0
  for l in levels:
   t=l["phase"];seen=set();ck(not l.get("unfinished_keys",[]),"no inherited unfinished forced key")
   for k,v in l["entries"]:
    ck(type(k)==int and 0<=k<len(stages[t]["states"])*19**width*8 and k not in seen and v in (0,1,2),"forced exact key value")
    ck(k%8<1<<(25-t),"forced remaining code")
    seen.add(k);count+=1
  forced_counts.append({"input":name,"count":count})
 ck(forced_counts[1]["count"]==66624,"old third forced total")
 late={};late_records=0;late_live=0
 ck(inp["lateBase"]["complete"] and inp["lateBase"]["middle_guards"] is None,"late complete no middle profiles")
 for l in inp["lateBase"]["levels"]:
  t=l["phase"];ck(t not in late and 53<=t<=65,"late exact phase");m={}
  for row in l["entries"]:
   ck(len(row)==7,"late seven fields");i,x,y,z,v,eta,reason=row
   k=(i,x,y,z);ck(0<=i<len(stages[t]["states"]) and all(type(q)==int and 0<=q<=18 for q in (x,y,z)) and k not in m,"late exact key")
   ck(v in (0,1) and (eta==-1 if not v or t==65 else eta in (0,1)),"late exact choice")
   m[k]=(v,eta,reason);late_records+=1;late_live+=v
   if t==53:
    old=third[t].get((i,x,y))
    ck(not (v and old and old[0]&(1<<z) and not old[1]&(1<<z)),"late positive never conflicts with old negative")
  late[t]=m
 ck(set(late)==set(range(53,66)) and late_records==8227 and late_live==13,"late coverage")
 contexts={}
 for c in inp["thirdBase"]["incoming_contexts"]:
  ck(c["complete"] and c["id"]==2*c["c21"]+c["low21"] and c["id"] not in contexts,"same incoming context")
  for q in c["triples"]:ck(all(type(q[n])==int and 0<=q[n]<=18 for n in ["x22","y22","z22","extra21_12","extra21_13","extra21_14"]),"saved incoming coefficients")
  contexts[c["id"]]=c
 ck(set(contexts)=={0,1,2,3} and sum(len(c["triples"]) for c in contexts.values())==25382,"all four incoming images")
 preimages={}
 for a in inp["thirdBase"]["incoming_preimages"]:
  c=contexts[a["context"]];ck(a["complete"] and a["preimage"] not in preimages,"unique complete preimage")
  ck(a["c21"]==c["c21"] and a["low21"]==c["low21"] and len(a["row21"])==12,"same actual retained carry context")
  ck(0<=a["old_index"]<len(stages[22]["states"]),"preimage base index")
  ns=a["candidate_indices"];ck(ns==sorted(set(ns)) and all(0<=n<len(c["triples"]) for n in ns),"complete saved candidate order")
  preimages[a["preimage"]]=a
 ck(len(preimages)==146 and sum(len(a["candidate_indices"]) for a in preimages.values())==533546,"all saved candidate lists")
 decisions={}
 for d in inp["thirdBase"]["future_decisions"]:
  k=(d["preimage"],d["future"]);a=preimages[d["preimage"]]
  ck(k not in decisions and d["parameter"]==a["parameter"] and d["old_index"]==a["old_index"] and d["c21"]==a["c21"],"original decision binding")
  ck(len(d["carries"])==3 and all(c in (0,1) for c in d["carries"]) and type(d["feasible"])==bool,"same forced bits")
  decisions[k]=d
 ck(len(decisions)==549 and sum(d["feasible"] for d in decisions.values())==527,"old decision scope")
 projections={}
 for p in inp["projection"]["decisions"]:
  k=(p["preimage"],p["future"]);ck(k not in projections and k in decisions,"projection one-to-one")
  d=decisions[k];ck(all(p[n]==d[n] for n in ["parameter","old_index","c21","carries"]),"projection original identity")
  status=p["status"]
  ck(status==("RETAINED_OLD_NEGATIVE" if not d["feasible"] else status) and (not d["feasible"] or status in ["CHOSEN_WITNESS_FAILS_PARENT_UNRESOLVED","CHOSEN_WITNESS_EXTENDS_TO65"]),"projection status scope")
  if d["feasible"]:
   ck(len(p["path"])==29 and [q["phase"] for q in p["path"]]==list(range(25,54)),"recorded old chosen path phases")
   e=d["witness"]["endpoint"];ck(e["phase"]==25 and p["path"][0]["state"]==[e["old_index"],e["first_extra"],e["second_extra"],e["third_extra"]],"saved path starts same endpoint")
   ck(p["path"][-1]["state"]==p["terminal53"],"same chosen terminal")
   for q in p["path"]:
    t=q["phase"];i,x,y,z=q["state"];r=third[t].get((i,x,y));ck(r is not None and r[0]&(1<<z) and r[1]&(1<<z),"recorded original positive bit")
    ck(q["eta"]==(None if t==53 else (1 if r[2]&(1<<z) else 0)),"recorded original choice")
   end=tuple(p["terminal53"]);ck(end in late[53],"chosen late key")
   ck(bool(late[53][end][0])==(status=="CHOSEN_WITNESS_EXTENDS_TO65"),"projection exact late polarity")
  projections[k]=p
 stats=collections.Counter(p["status"] for p in projections.values())
 ck(stats=={"CHOSEN_WITNESS_FAILS_PARENT_UNRESOLVED":526,"RETAINED_OLD_NEGATIVE":22,"CHOSEN_WITNESS_EXTENDS_TO65":1},"retained22+1 reopen526")
 roots={tuple(p[n] for n in ("V","K","x","y")) for p in inp["thirdBase"]["surviving_parameters"]}
 ck(len(roots)==136 and len(inp["thirdBase"]["records"])==575,"136 roots575 records")
 for r in inp["thirdBase"]["records"]:
  a=preimages[r["preimage"]];ck(tuple(a["parameter"]) in roots and bool(r["retained_future"]),"retained source record")
  for w in r["retained_future"]:ck(decisions[r["preimage"],w]["feasible"],"only prior positive record alternatives")
 text=source.decode();prior=(OUT/"reference/original_third_program.js").read_text();late_source=(OUT/"reference/late_program.js").read_text()
 current_blocks=blocks(text);old_blocks=blocks(prior);late_blocks=blocks(late_source)
 expected=["loadTwo","loadThird","halt","clockBudget","enterState","reserveBucket","transition","low","lowerDead","update","thirdDeadAt","future","forced","witness","verifySavedPositive","retain","check"]
 ck(set(current_blocks)==set(expected),"all17 complete inner functions")
 exact_names=["loadTwo","halt","clockBudget","enterState","reserveBucket","transition","low","update"]
 full_functions=[]
 for name in expected:
  cur=current_blocks[name];old=old_blocks.get(name)
  if name in exact_names:ck(cur==old,"complete unchanged original function")
  full_functions.append({"name":name,"current":cur,"current_pin":pin(cur.encode()),"previous":old,"previous_pin":pin(old.encode()) if old else None,"exact_original":cur==old if old else False})
 for name in ("norm","integer","isMask"):
  pattern=r"(?m)^ const "+name+r"=.*$"
  a=re.search(pattern,text);b=re.search(pattern,prior);ck(a is not None and b is not None and a[0]==b[0],"exact original primitive "+name)
 ck("if(t>53)return false;" in current_blocks["lowerDead"],"lower projections stop53")
 ck("if(t===65){live=true;" in current_blocks["future"] and "if(t===53){live=true;" not in current_blocks["future"],"free terminal only65")
 ck("if(inherited&&(inherited.v&bit))" in current_blocks["future"],"late complete-only reuse")
 ck("return !!(inherited.l&bit);" in current_blocks["future"],"late true and false polarity")
 ck("if(lowerDead(t,i,x,y)||thirdDeadAt(t,i,x,y,z))return false;" in current_blocks["future"],"old only negative pruning")
 ck("for(const eta of [preferred,1-preferred])" in current_blocks["future"] and "for(const eta of [preferred,1-preferred])" in current_blocks["forced"],"both inward alternatives remain")
 ck("r.p|=bit;" in current_blocks["future"] and "r.p&=~bit;r.v|=bit;" in current_blocks["future"],"pending distinct from completed")
 ck("m.set(k,null);" in current_blocks["forced"] and "m.set(k,0);return false;" in current_blocks["forced"],"forced pending distinct")
 ck("const a=preimages.get(d.preimage),ctx=contexts.get(a.context),code=d.carries[0]+2*d.carries[1]+4*d.carries[2];" in current_blocks["check"],"same code assembly")
 ck("for(let pos=0;pos<a.candidate_indices.length;pos++)" in current_blocks["check"],"exact complete candidate iteration")
 ck("if(d&&d.feasible===false)" in text,"only completed negative records dropped")
 ck("unfinished_keys:" in text and "active_decision:active" in text,"partial completion retained")
 ck("incomingContext(" not in text and "for(let a=0;a<19" not in text,"no incoming reenumeration")
 ck("middle_guard" not in text and "head55" not in text and "head56" not in text and "head57" not in text,"no conditional late guard")
 ck(boundary["algorithm_limits"]=={"max_entered_states":2000000,"max_memo_buckets":500000,"max_transition_attempts":4000000,"max_elapsed_ms":30000},"exact algorithm limits")
 ck(boundary["driver_requirements"]=={"wall_seconds":60,"node_max_old_space_mib":1536,"process_memory_limit_mib":2048,"max_result_bytes":134217728,"exclusive_output":True,"automatic_retry":False},"exact host contract")
 comparison={"schema":"p196-reopening65-independent-source-interface-comparison-v1","status":"PASS","source":pin(source),"boundary":pin(boundary_raw),
  "checks":dict(checks),"check_count":sum(checks.values()),"inputs":input_records,"function_count":17,"functions":full_functions,
  "counts":{"one":one_count,"two":38020,"third":75390,"third_negative":67893,"old_forced_third":66624,"late":late_records,"late_positive":late_live,
   "incoming_contexts":4,"incoming_triples":25382,"preimages":146,"candidate_indices":533546,"old_decisions":549,"retained_negative":22,"retained_positive":1,"reopened":526,"prior_records":575,"prior_roots":136},
  "scope":"Static source and existing data interfaces only. No query, future(), forced(), update(), low(), incoming enumeration, or witness extension function is invoked.",
  "query_invocations":0,"primitive_function_invocations":0,"Lean_invocations":0,"elapsed_seconds":time.monotonic()-started}
 result_pin=write("COMPARISON.json",comparison)
 print(json.dumps({"status":"PASS","comparison":result_pin,"checks":comparison["check_count"],"functions":17,"elapsed_seconds":comparison["elapsed_seconds"]}))
if __name__=="__main__":main()
