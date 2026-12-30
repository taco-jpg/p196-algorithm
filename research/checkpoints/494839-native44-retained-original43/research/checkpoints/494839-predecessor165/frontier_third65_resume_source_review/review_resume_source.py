#!/usr/bin/env python3
"""Static complete-source/API review. No query or primitive function is invoked."""
import hashlib,json,re
from pathlib import Path
ROOT=Path("/workspace/scratch/494839441414")
OUT=ROOT/"frontier_third65_resume_source_review"
CUR=ROOT/"root_third65_resume_preparation"
OLD=ROOT/"frontier_third65_reopening_source_review"
DATA=ROOT/"frontier_third65_partial_data_review"
def pin(raw):
 if isinstance(raw,str):raw=raw.encode()
 return {"git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest(),"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest()}
def read(p):return json.loads(p.read_bytes())
def save(path,v):
 raw=(json.dumps(v,indent=2,ensure_ascii=False)+"\n").encode();p=OUT/path;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(raw);return pin(raw)
checks=[]
def ck(name,p,evidence=None):
 checks.append({"name":name,"pass":bool(p),"evidence":evidence})
 if not p:raise AssertionError(name)
def blocks(text):
 ans={}
 for m in re.finditer(r"\bfunction\s+([A-Za-z][A-Za-z0-9_]*)\s*\(",text):
  name=m.group(1)
  if name in ("reopenThirdColumnTo65","resumeThirdColumnTo65"):continue
  start=text.find("{",m.end());depth=0;i=start;quote=None;line=False;block=False;escape=False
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
   elif ch in ("'",'"',chr(96)):quote=ch
   elif ch=="{":depth+=1
   elif ch=="}":
    depth-=1
    if depth==0:ans[name]=text[m.start():i+1];break
   i+=1
  ck("full lexical function "+name,name in ans)
 return ans
source=(CUR/"resume_third_column_to65.js").read_text()
boundary_raw=(CUR/"BOUNDARY.json").read_bytes();boundary=json.loads(boundary_raw)
old=(OLD/"source/reopen_third_column_to65.js").read_text()
old_boundary=read(OLD/"source/BOUNDARY.json");inverse=read(OUT/"source/WHOLE_SOURCE_INVERSE.json")
prior_api=read(OLD/"COMPLETE_API.json");prior_review=read(OLD/"REVIEW.json")
prior_data=read(DATA/"REVIEW.json");prior_comparison=read(DATA/"COMPARISON.json")
ck("current source exact",pin(source)==boundary["program"]==inverse["current"] and pin(source)["git_blob"]=="3a34caced3dc57d58d012dcd1e601ebc04551f92")
ck("current boundary exact",pin(boundary_raw)["git_blob"]=="dc241ec196b7eef2c15913aa1bb6dc00a43585f8")
ck("complete predecessor exact",pin(old)==inverse["old"]==prior_review["source"] and pin(old)["git_blob"]=="d92540e70b164ebc254214ad847854451a53ef7d")
ck("inverse exact",pin((OUT/"source/WHOLE_SOURCE_INVERSE.json").read_bytes())==boundary["source_provenance"]["source_inverse"])
cur=old;edits=[]
for n,e in enumerate(inverse["edits"]):
 ck("unique forward region "+str(n),cur.count(e["old"])==1)
 p=cur.index(e["old"]);ck("forward exact offset "+str(n),p==e["offset_after"])
 cur=cur[:p]+e["replacement"]+cur[p+len(e["old"]):]
 edits.append({"ordinal":n,"offset_after":p,"full_before":e["old"],"full_after":e["replacement"],"before_pin":pin(e["old"]),"after_pin":pin(e["replacement"])})
ck("exact20 edits",len(edits)==20);ck("whole forward bytes",cur==source)
for n,e in reversed(list(enumerate(inverse["edits"]))):
 p=e["offset_after"];ck("reverse complete region "+str(n),cur[p:p+len(e["replacement"])]==e["replacement"])
 cur=cur[:p]+e["old"]+cur[p+len(e["replacement"]):]
ck("whole reverse bytes",cur==old)
cb=blocks(source);ob=blocks(old)
names=["loadTwo","loadThird","halt","clockBudget","enterState","reserveBucket","transition","low","lowerDead","update","thirdDeadAt","future","forced","witness","verifySavedPositive","retain","check"]
changed={"future","forced","witness","check"}
ck("same17 complete inner functions",set(cb)==set(ob)==set(names))
functions=[]
for name in names:
 a=cb[name];b=ob[name];ck("complete function change boundary "+name,(a!=b)==(name in changed))
 functions.append({"name":name,"current":a,"current_pin":pin(a),"previous":b,"previous_pin":pin(b),"byte_exact":a==b})
ck("13 unchanged whole functions",sum(x["byte_exact"] for x in functions)==13)
inline=[]
for name in ("assert","key","MASK","integer","isMask","norm"):
 pat=r"(?m)^ const "+name+r"=.*$";a=re.search(pat,source);b=re.search(pat,old)
 ck("exact complete inline helper "+name,a is not None and b is not None and a[0]==b[0])
 inline.append({"name":name,"full":a[0],"pin":pin(a[0]),"exact_predecessor":True})
start=source.index(" assert(Array.isArray(resumes)");end=source.index(" const counters=",start);loader=source[start:end]
requirements=[
 ("same65 schemas",'history.schema==="P196.sparse-third-column-reopening-through65.v1"||history.schema==="P196.sparse-third-column-resume-through65.v1"'),
 ("partial history contract",'history.status==="INCOMPLETE_SAVED_MEMO_NO_UNFINISHED_NEGATIVE_CLAIMS"&&!history.complete'),
 ("disjoint future deltas","assert((old.v&v)===0"),
 ("disjoint late originals","assert(!((late.get(l.phase)?.get(k)?.v||0)&v)"),
 ("complete mask subsets","(p&v)===p&&(w&p)===w"),
 ("all44 future phases","phases.size===44&&historyFuture===history.counts.completed_future_states"),
 ("complete forced values","integer(v,0,2)&&!m.has(k)"),
 ("remaining actual carry code","k%8<(1<<(25-l.phase))"),
 ("all3 forced phases","forcedPhases.size===3&&historyForced===history.counts.completed_forced_states"),
 ("exact cumulative decisions","JSON.stringify(previous)===JSON.stringify(d)"),
 ("all earlier decisions retained","priorKeys.every(k=>currentKeys.has(k))"),
 ("cursor not already completed","!resumedDecisions.has(cursorKey)"),
 ("cursor exact complete prefix","resumeCursor.completed_candidates===resumeCursor.candidate_position")]
for name,fragment in requirements:ck(name,fragment in loader)
ck("pending histories not imported","unfinished_keys" not in loader)
f=cb["future"];g=cb["forced"];w=cb["witness"];c=cb["check"]
ck("future inherited lookup before new work",f.index("const continued=resumedFuture")<f.index('enterState("entered_future_states")'))
ck("future complete-bit polarity","continued&&(continued.v&bit)" in f and "return !!(continued.l&bit);" in f)
ck("forced inherited lookup before new work",g.index("const retained=resumedForced")<g.index('enterState("entered_forced_states")'))
ck("forced unknown distinct","if(retained!==undefined)" in g and "return retained>0;" in g)
ck("same actual three carry code","code=d.carries[0]+2*d.carries[1]+4*d.carries[2]" in c and "if(u.h0!==(code&1))" in g and "code>>1" in g)
ck("same forced split","if(t===25)return future(t,i,x,y,z);" in g)
ck("free65 terminal only","if(t===65){live=true;" in f and "if(t===53){live=true;" not in f)
ck("both alternatives preserved",all("for(const eta of [preferred,1-preferred])" in b for b in (f,g)))
ck("future pending not committed",f.index("r.p|=bit")<f.index("let live=false")<f.index("r.p&=~bit;r.v|=bit"))
ck("forced false after both branches",g.rfind("m.set(k,0);return false;")>g.index("for(const eta"))
ck("resumed forced witness exact choice","v=resumedForced.get(t).get(k)??forcedMemo.get(t).get(k);" in w)
ck("resumed future witness exact choice","const r=prior&&(prior.v&bit)?prior:continued&&(continued.v&bit)?continued:memo.get(t).get(k);" in w)
ck("old chosen witness not replayed",len(re.findall(r"\bverifySavedPositive\s*\(",source))==1)
ck("completed decisions skipped","if(decisionMap.has(k))return;" in c)
ck("only cursor prefix skipped","const startPosition=k===cursorKey?resumeCursor.candidate_position:0;" in c)
ck("same saved candidate list","for(let pos=startPosition;pos<a.candidate_indices.length;pos++)" in c)
ck("completion after candidate false","active.completed_candidates=pos+1;active.candidate_position=pos+1;" in c)
ck("negative only after candidate loop",c.index("retain({")>c.index("active.completed_candidates=pos+1"))
ck("unknown alternatives retained","if(d&&d.feasible===false)" in source and "for(const r of resumeLast.records)" in source)
ck("cumulative exclusions separate","const cumulativeExcluded=thirdBase.surviving_parameters.filter" in source)
ck("only fresh future exported","const levels=Array.from(memo," in source and "memo_extension:levels" in source)
ck("only fresh forced exported","const forcedLevels=Array.from(forcedMemo," in source and "forced_extension:forcedLevels" in source)
ck("pending future separate","unfinished_keys:Array.from(m" in source and "if(!r.v)return null" in source)
ck("pending forced null not exported","if(v===null)return false" in source)
ck("unresolved cumulative accounting","unresolved_old_positive_decisions:originals.size-decisions.length" in source)
ck("entire prior input loader exact",source[source.index(" const stages="):start]==old[old.index(" const stages="):old.index(" const counters=")])
ck("complete source limits exact",source[source.index(" const cap="):source.index(" assert(twoBase.complete")]==old[old.index(" const cap="):old.index(" assert(twoBase.complete")])
ck("all ten prior argument pins exact",boundary["inputs"][:10]==old_boundary["inputs"] and len(boundary["inputs"])==11)
ck("algorithm limits unchanged",boundary["algorithm_limits"]==old_boundary["algorithm_limits"])
ck("host resource requirements unchanged",boundary["driver_requirements"]==old_boundary["driver_requirements"])
ck("width15 depth scope",boundary["phase_interval"]==[22,65] and boundary["full_depth_interval"]==[15,4])
ck("same actual guard contract",boundary["actual_guard_rule"]==old_boundary["actual_guard_rule"])
ck("same free terminal contract",boundary["terminal_rule"]==old_boundary["terminal_rule"])
ck("uninvoked source boundary",all(boundary[k]==0 for k in ("source_function_invocations","old_query_replays","incoming_image_enumerations","Lean_invocations")))
ck("old host failure preserved",boundary["original_host_qualification"]=={"outcome":"RAW_RESULT_RETAINED_PROCESS_OR_HOST_FAILURE","kill_reason":"RSS_UNOBSERVABLE","original_not_replayed":True,"original_not_relabelled":True})
inputs=[];selected={}
for row in boundary["inputs"]:
 raw=Path(row["path"]).read_bytes();ck("full authenticated input "+row["argument"],pin(raw)==row["pin"]);inputs.append(row)
 if row["argument"] in ("thirdBase","resume0"):selected[row["argument"]]=json.loads(raw)
snap=selected["resume0"];third=selected["thirdBase"]
ck("exact reviewed partial result",boundary["inputs"][-1]["pin"]==prior_data["result"] and prior_data["result"]["git_blob"]=="7f275b56bce121575fee68fd4eae132a4c31adff")
ck("reuse prior full data peer",pin((DATA/"REVIEW.json").read_bytes())==boundary["source_provenance"]["partial_saved_data_peer"] and prior_comparison["check_count"]==5783559)
ck("965 prior candidate proof retained",prior_comparison["checks_by_category"]["965_completed_active_candidates"]==1 and prior_comparison["checks_by_category"]["interrupted_candidate_unrecorded"]==1)
ck("111roots472records218decisions",len(snap["surviving_parameters"])==111 and len(snap["records"])==472 and len(snap["future_decisions"])==218)
ck("1310870future348294forced",snap["counts"]["completed_future_states"]==1310870 and snap["counts"]["completed_forced_states"]==348294)
ck("partial original retained",snap["complete"] is False and snap["status"]=="INCOMPLETE_SAVED_MEMO_NO_UNFINISHED_NEGATIVE_CLAIMS")
ck("unrecorded interruption never imported",snap["counts"]["unfinished_entered_states"]==1 and snap["counts"]["pending_future_bits"]==0 and all(not x["unfinished_keys"] for x in snap["forced_extension"]))
cursor=snap["stopped"]["active_decision"]
ck("exact82/0/965 cursor",cursor==boundary["scope"]["resume_cursor"]=={"preimage":82,"future":0,"candidate_position":965,"completed_candidates":965,"last_candidate_index":965})
resumed={(d["preimage"],d["future"]):d for d in snap["future_decisions"]}
original={(d["preimage"],d["future"]):d for d in third["future_decisions"]}
ck("218 unique completed decisions",len(resumed)==218)
for key,d in resumed.items():
 o=original[key];ck("retained full decision context "+str(key),all(d[k]==o[k] for k in ("parameter","old_index","c21","carries")) and type(d["feasible"]) is bool)
unresolved=[d for d in third["future_decisions"] if (d["preimage"],d["future"]) not in resumed]
ck("331 remaining old positives",len(unresolved)==331 and all(d["feasible"] for d in unresolved))
ck("cursor first remaining decision",(unresolved[0]["preimage"],unresolved[0]["future"])==(82,0))
pre=next(a for a in third["incoming_preimages"] if a["preimage"]==82)
ck("saved candidate965 identity",pre["candidate_indices"][965]==965 and len(pre["candidate_indices"])>965)
ck("old host review preserves qualification",prior_comparison["host_outcome"]=="RAW_RESULT_RETAINED_PROCESS_OR_HOST_FAILURE" and prior_comparison["host_kill_reason"]=="RSS_UNOBSERVABLE")
ck("prior actual API unchanged",prior_api["source"]==pin(old) and prior_api["current_actual_companion"]["source"]["git_blob"]=="0b6d4650c61f940214cdb72d3031ea0e0e6b373f")
ck("full14 physical API records",prior_api["physical_primitives"]["counts"]["complete_records"]==14)
api={"schema":"p196-third65-resume-complete-source-api-v1","status":"SOURCE_ONLY_NOT_INVOKED","source":pin(source),"boundary":pin(boundary_raw),
 "full_outer_function":source,"ordered_arguments":[r["argument"] for r in inputs[:10]]+["resumes=[resume0]","limits=algorithm_limits"],
 "complete_inner_functions":functions,"complete_inline_helpers":inline,"new_full_loader":loader,"new_full_loader_pin":pin(loader),
 "current_actual_companion":prior_api["current_actual_companion"],"physical_primitives":prior_api["physical_primitives"],
 "input_interpretation":prior_api["input_interpretation"],
 "resume_interpretation":{"future":"44 phase maps of complete [i,x,y,visited,live,choice]19-bit masks; pending masks excluded.",
 "forced":"Three phase22/23/24 maps of encoded(i,x,y,z,remaining_code) keys and complete values0/1/2. Null excluded.",
 "decisions":"218 cumulative decisions retain their exact original preimage and actual c22,c23,c24.",
 "cursor":"Skip only965 independently authenticated false candidates for82/0; re-enter interrupted candidate965.",
 "history":"Keep all prior authenticated snapshot files. Export fresh deltas only.",
 "qualification":"This exact call supplies one history7f275. Future history files require their own identity and data/custody binding."},
 "source_function_invocations":0,"primitive_invocations":0,"Lean_invocations":0}
api_pin=save("COMPLETE_API.json",api)
comparison={"schema":"p196-third65-resume-independent-source-api-comparison-v1","status":"PASS_STATIC_NO_QUERY",
 "source":pin(source),"boundary":pin(boundary_raw),"predecessor":pin(old),"whole_inverse":pin((OUT/"source/WHOLE_SOURCE_INVERSE.json").read_bytes()),
 "full_edit_regions":edits,"whole_forward_exact":True,"whole_reverse_exact":True,"complete_functions":functions,"inline_helpers":inline,
 "complete_api":api_pin,"check_count":len(checks),"checks":checks,"exact_input_bindings":inputs,
 "prior_source_peer":pin((OLD/"REVIEW.json").read_bytes()),"prior_data_peer":pin((DATA/"REVIEW.json").read_bytes()),
 "prior_complete_api":pin((OLD/"COMPLETE_API.json").read_bytes()),
 "current_call":{"histories":1,"cursor":cursor,"completed_decisions":218,"remaining_decisions":331,
 "complete_future_reused":1310870,"complete_forced_reused":348294,"prior_roots":111,"prior_records":472,"source_status":"NOT_INVOKED"},
 "original_host_qualification":boundary["original_host_qualification"],
 "query_invocations":0,"source_or_primitive_function_invocations":0,"original_data_equation_review_repeated":False,"Lean_invocations":0,"ref_actions":0}
comp_pin=save("COMPARISON.json",comparison)
save("INPUT_BINDINGS.json",{"schema":"p196-third65-resume-reviewed-input-bindings-v1","source":pin(source),"boundary":pin(boundary_raw),"inputs":inputs,"call_mapping":boundary["call_mapping"]})
print(json.dumps({"status":"PASS_STATIC_NO_QUERY","checks":len(checks),"functions":17,"unchanged_functions":13,"inverse_regions":20,"api":api_pin,"comparison":comp_pin}))
