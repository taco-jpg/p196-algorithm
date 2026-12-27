function verifyFull93Recovery372IndependentSource(input,U) {
"use strict";
const checks=[];
function ok(label,value,detail=null){checks.push({label,pass:value===true,...(value===true?{}:{detail})});}
function stable(v){if(v===null||typeof v!=="object")return JSON.stringify(v);if(Array.isArray(v))return "["+v.map(stable).join(",")+"]";return "{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+stable(v[k])).join(",")+"}";}
function same(a,b){return stable(a)===stable(b);}
function rec(v){return {bytes:v.bytes,computed_git_blob:v.computed_git_blob,sha256:v.sha256};}
function rawId(s){return U.rawIdentity(U.utf8Encode(s,33554432));}
function auth(row,label){const actual=rawId(row.body);ok(label,same(actual,rec(row.record)));return actual;}
function contains(s,items,label){ok(label,items.every(x=>s.includes(x)),items.filter(x=>!s.includes(x)));}
function block(source,name,level=4){
 const lines=source.split("\n"),prefix=" ".repeat(level)+"def "+name+"(";
 const start=lines.findIndex(l=>l.startsWith(prefix));if(start<0)throw Error("Missing source function "+name);
 let end=start+1;
 for(;end<lines.length;end++)if(lines[end].trim()&&!lines[end].startsWith(" ".repeat(level+1))&&/^(?: {0,4})(?:def |class |if __name__)/.test(lines[end]))break;
 return lines.slice(start,end).join("\n");
}
function ordered(s,items,label){let at=-1,good=true;for(const x of items){const next=s.indexOf(x,at+1);if(next<=at){good=false;break;}at=next;}ok(label,good);}
ok("source-only input schema",input.schema==="p196-full93-current372-independent-source-input-v1");
const sourceIdentity=auth(input.source_package,"complete immutable source package");
ok("source-input selected pin",same(sourceIdentity,input.expected_source_record));
const I=JSON.parse(input.source_package.body),P=I.inverse.pool,ids={...I.selected};
const H=P[ids.controller].body,S=JSON.parse(P[ids.spec].body),W=P[ids.workflow].body,A=JSON.parse(P[ids.activation].body),Sel=P[ids.selector].body;
const BH=P[I.baseline.controller].body,BS=JSON.parse(P[I.baseline.spec].body),Bsel=P[I.baseline.selector].body;
const NS=JSON.parse(P[I.native.scope].body),inv=I.inverse;
ok("utility exact original",I.byte_utility_ref==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
for(const [key,value]of Object.entries(P)){auth(value,"whole body "+key);ok("pool identity key "+key,key===value.record.computed_git_blob);}
let stages=0,positions=0;
for(const pair of inv.pairs){
 let current=pair.before_ref===null?"":P[pair.before_ref].body;const start=current,stack=[];
 for(let i=0;i<pair.stages.length;i++){
  const stage=pair.stages[i],ps=stage.positions;
  ok("position order "+pair.name+"/"+i,Array.isArray(ps)&&ps.length>0&&ps.every((p,j)=>Number.isInteger(p)&&p>=0&&(j===0||p>=ps[j-1]+stage.before.length)));
  ok("forward exact spans "+pair.name+"/"+i,ps.every(p=>current.slice(p,p+stage.before.length)===stage.before));
  stack.push({stage,ps:ps.map((p,j)=>p+j*(stage.after.length-stage.before.length))});
  for(let j=ps.length-1;j>=0;j--)current=current.slice(0,ps[j])+stage.after+current.slice(ps[j]+stage.before.length);
  stages++;positions+=ps.length;
 }
 ok("whole forward "+pair.name,current===P[pair.after_ref].body);
 for(let i=stack.length-1;i>=0;i--){
  const {stage,ps}=stack[i];ok("reverse exact spans "+pair.name+"/"+i,ps.every(p=>current.slice(p,p+stage.after.length)===stage.after));
  for(let j=ps.length-1;j>=0;j--)current=current.slice(0,ps[j])+stage.before+current.slice(ps[j]+stage.after.length);
 }
 ok("whole reverse "+pair.name,current===start);
}
ok("inverse declared counts independently derived",same(inv.summary,{pairs:inv.pairs.length,stages,positions}));
ok("one selected pair per current file",inv.pairs.length===22&&I.files.length===22);
ok("22 unique current paths",new Set(I.files.map(x=>x.path)).size===22);
for(const row of I.files){
 ok("safe selected path "+row.path,!row.path.startsWith("/")&&!row.path.split("/").some(x=>x===""||x==="."||x==="..")&&!row.path.includes("\\"));
 ok("whole-file selected record "+row.path,same(row.record,P[row.body_ref].record));
 ok("inverse covers current path "+row.path,inv.pairs.some(p=>p.after_path===row.path&&p.after_ref===row.body_ref));
}
for(const n of ["controller","spec","workflow","activation","selector"])ok("selected immutable "+n,I.files.some(f=>f.body_ref===ids[n])&&ids[n]===input.expected_selected[n]);
const pre=new Map(I.source_preflight_files.map(r=>[r.path,r]));
const expectedPre=new Map(I.files.filter(x=>x.path!==S.workflow.activation_path).map(x=>[x.path,x]));
ok("exact21 preflight files",pre.size===21&&I.source_preflight_files.length===21);
ok("preflight excludes only inactive activation",same([...pre.keys()].sort(),[...expectedPre.keys()].sort()));
for(const[path,r]of pre)ok("preflight exact pin "+path,same(r,expectedPre.get(path)));
ok("12 selected runtime bodies",S.source_files.length===12);
for(const row of S.source_files)ok("runtime source map "+row.path,pre.has(row.path)&&same(rec(row),pre.get(row.path).record));
ok("transport metadata alias matches current source",S.transport.path===S.source_files.find(r=>r.computed_git_blob==="cfacdfe98ddd58095f33d78d23ab0fdf83ac8ed5").path);
ok("transport exact bytes unchanged",same(rec(S.transport),rec(BS.transport)));
for(const key of ["runtime","native_limits","native_group_caps","native_prior_debits","compact_preparation_limits","current_job_metadata","limits","component","nested356","producer","producer_native","audit_producer","audit_producer_native","retained_audit","failed366","failed366_producer","failed366_source_authority","failed366_binding_expected","host_binding_export"])
 ok("literal inherited contract "+key,same(S[key],BS[key]));
ok("retained369 changes only authority paths",same({...S.parent,root_custody_review_file:BS.parent.root_custody_review_file,independent_custody_review_file:BS.parent.independent_custody_review_file},BS.parent));
for(const r of ["root_custody_review","independent_custody_review"])
 ok("retained369 authority "+r,pre.has(S.parent[r+"_file"])&&same(pre.get(S.parent[r+"_file"]).record,S.parent[r+"_record"]));
for(const r of ["root_custody_review","independent_custody_review","log","closure"])
 ok("current372 authority "+r,pre.has(S.current372[r+"_file"])&&same(pre.get(S.current372[r+"_file"]).record,S.current372[r+"_record"]));
ok("literal native component",I.native.controller==="a02502cb75274abeedab9f8bde82592fed8675a0"&&I.native.scope==="7e1852c933a6c9db6e76d712cbcadd9e88443432"&&I.native.inactive==="b7835502248a22725001c504a094659da27df04d");
ok("literal native metadata",same(S.component.native_counts,NS.counts));
ok("full24 then25+44",NS.targets.length===2&&same(NS.targets.flatMap(r=>r.full_statements).map(r=>r.explicit_arguments),[24,25,44]));
ok("retained25/60 initial64 final27/66",same([S.counts.retained_parent_objects,S.counts.retained_parent_context_files,S.counts.initial_context_files,S.counts.final_context_objects,S.counts.final_context_files],[25,60,64,27,66]));
ok("finite1200 prior0",same(S.native_group_caps,{wall_seconds:1200,cpu_seconds:1200})&&same(S.native_prior_debits,{attempts:0,wall_seconds:0,cpu_seconds:0}));
ok("native8GiB thread1 audit60",S.native_limits.virtual_memory_bytes===8589934592&&S.native_limits.threads===1&&S.native_limits.per_audit_wall_seconds===60);
ok("future current authorities allNULL",Object.values(S.future).every(v=>v===null));
ok("inactive execution/base/clearance",A.state==="INACTIVE_SOURCE_ONLY"&&A.base_commit===null&&A.root_host_review===null&&A.fresh_carrier_clearance===null);
ok("inactive exact new carrier and source pins",A.parent_artifact_id===17977269883&&A.controller_git_blob===ids.controller&&A.spec_git_blob===ids.spec&&A.workflow_git_blob===ids.workflow);
ok("optional carrier futureNULL",["current_artifact","current_manifest_record","current_selection","current_source_review"].every(k=>S.runtime_companion[k]===null));
const R=JSON.parse(P[I.authority.root372].body),Q=JSON.parse(P[I.authority.peer372].body),C=JSON.parse(P[I.authority.log_closure].body),log=P[I.authority.original_log].body,cur=S.current372;
const execution=Object.fromEntries(["source_commit","base_commit","run_id","job_id","attempt"].map(k=>[k,cur[k]]));
ok("root historical372 execution",same(R.execution,execution));
ok("peer historical372 execution",same(Q.execution,{...execution,terminal_outcome:"FAILURE"}));
ok("closure historical372 execution",Object.keys(execution).every(k=>C[k]===execution[k]));
ok("exact genuine current372 carrier",same(cur.artifact,{id:17977269883,bytes:9081714150,sha256:"db7fbb27d30a713b98962b36ed841d8a77a8f6d08f57462d01fcbd45b8ed7012"}));
ok("root carrier identity join",cur.artifact.id===R.new_primary.id&&cur.artifact.bytes===R.new_primary.bytes&&cur.artifact.sha256===R.new_primary.sha256&&cur.artifact_name===R.new_primary.name);
ok("peer carrier identity join",Q.custody.output_primary.id===cur.artifact.id&&Q.custody.output_primary.size_in_bytes===cur.artifact.bytes&&Q.custody.output_primary.digest==="sha256:"+cur.artifact.sha256);
ok("original binding root/peer/closure joins",same(rec(R.new_primary_binding),cur.binding_record)&&same(Q.custody.binding_record,cur.binding_record)&&same(C.observed_collection.binding_record,cur.binding_record));
ok("reported68payload plus self69",cur.payload_files===68&&cur.regular_files===69&&R.reported_payload_files===68&&R.reported_regular_files===69&&Q.custody.payload_files===68&&Q.custody.regular_files_including_binding===69);
ok("past zero native not measured acceptance",R.native_processes===0&&R.native_wall_debit===0&&R.native_cpu_debit===0&&Q.conclusion.native_started===false&&Q.conclusion.native_acceptance===false);
ok("archive/binding/result still unheld",R.new_primary_binding_body_held===false&&R.original_host_result_body_held===false&&R.current_output_archive_requests===0&&Q.custody.archive_member_bijection_independently_verified===false);
ok("old369 closed and new endpoint unused",R.parent369_endpoint_state==="CONSUMED_ONCE_CLOSED"&&C.provider_calls===1&&C.output_archive_calls===0&&C.second_call_authorized===false);
ok("exact past failure",same(cur.outcome.failure,{type:"KeyError",message:"'current_primary_artifact'"})&&same(C.observed_failure,cur.outcome.failure));
ok("past component/native absent",cur.outcome.component_started===false&&cur.outcome.component_closed===false&&cur.outcome.native_failure===null&&cur.outcome.native_attempt_present===false&&cur.outcome.native_acceptance_present===false);
ok("past current bindings absent",cur.outcome.current_component_binding_present===false&&cur.outcome.materialized_component_binding_present===false);
ok("whole pastLOG no native or binding frames",log.includes("FOUNDATION93_CURRENT_FULL34_RECOVERY_HOST_FAILURE ")&&!log.includes("ORIGINAL18_NATIVE_RAW_BEGIN ")&&!log.includes("FOUNDATION93_HOST_BINDING_BEGIN "));
ok("past optional companion honestly absent",C.optional_companion==="OMITTED_NO_RUNTIME_COMPANION"&&Q.custody.runtime_companion===null);
const oldSource={};
for(const r of BS.source_files)oldSource[r.path]=rec(r);
oldSource[BS.workflow.controller_path]=P[I.baseline.controller].record;
oldSource[BS.workflow.spec_path]=P[I.baseline.spec].record;
oldSource[BS.workflow.inactive_path]=P[I.baseline.workflow].record;
for(const r of ["root_custody_review","independent_custody_review"])oldSource[BS.parent[r+"_file"]]=BS.parent[r+"_record"];
ok("all17 actual372 source records independently reconstructed",same(oldSource,S.current372_producer.source_records)&&Object.keys(oldSource).length===17);
ok("past export contract literal",same(S.current372_producer.host_binding_export,BS.host_binding_export)&&same(S.current372_producer.original_binding_export_report.caps,BS.host_binding_export));
const empty=S.current372_producer.original_binding_export_report;
ok("genuine empty export retains absences",same(empty.files,{})&&same(empty.export_errors,[])&&empty.raw_original_bytes_read===0&&empty.raw_frame_console_bytes===0&&same(empty.missing_originals,BS.host_binding_export.members));
ok("current versus all historical artifactIDs distinct",new Set([cur.artifact.id,S.parent.artifact.id,S.failed366.artifact.id,S.retained_audit.artifact.id,S.nested356.artifact.id]).size===5);
ok("finite current17GiB",S.limits.parent_max_archive_bytes===18253611008&&S.limits.parent_expanded_bytes===18253611008&&cur.artifact.bytes<S.limits.parent_max_archive_bytes);
ok("exact nested complete counts",S.limits.parent_zip_entries===8192&&S.failed366.regular_files===1872&&S.retained_audit.regular_files===413&&S.nested356.regular_files===1756);
ok("finite metadata,compact and22GiB collection",S.limits.selected_metadata_bytes===16777216&&S.limits.compact_zip_bytes===1610612736&&S.limits.collection_total_bytes===23622320128&&S.limits.collection_file_limit===8192);

const preflight=block(H,"source_preflight",0),acquire=block(H,"acquire"),current=block(H,"authenticate_parent"),retained=block(H,"authenticate_retained_full34"),run=block(H,"run"),execute=block(H,"execute_component"),close=block(H,"close"),collect=block(H,"collect",0),exp=block(H,"export_original_component_bindings",0);
contains(preflight,[
 'spec["current372"]["artifact"]["id"]','activation["state"] == "ROOT_BOUND_ONE_FAILED372_PRIMARY_FOR_FOUNDATION_FULL93"',
 'require(len(records) == 21','reviewed["parent369_endpoint_state"] == "CONSUMED_ONCE_CLOSED"',
 'reviewed["current_output_archive_requests"] == 0','independent["conclusion"]["native_started"] is False',
 'independent["conclusion"]["native_acceptance"] is False','same_object_replays','added_native_wall_debit',
 'source["source_commit"] not in (spec["parent"]["source_commit"],spec["current372"]["source_commit"])',
 'h.git(workspace,["show",activation["base_commit"]+":"+path])'
],"exact current authority and clean source closure before intake");
contains(preflight,['len(delta) == 5','{w["active_path"]:"A",w["activation_path"]:"M"}','"INACTIVE_SOURCE_ONLY"','base_commit=None','fresh_carrier_clearance=None'],"isolated exactly two activation paths");
ordered(run,['require_bound(self.spec)','self.current_job(token)','path=self.acquire(token)','self.authenticate_parent(path)','self.execute_component()'],"one request before authenticated native work");
contains(acquire,['fixed = self.spec','self.spec = {**fixed, "parent": fixed["current372"]}','return super().acquire(token)','finally:','self.spec = fixed'],"only new372 exposed to inherited one-shot acquisition");
ok("one inherited acquisition call",(H.match(/super\(\)\.acquire\(token\)/g)||[]).length===1);
contains(current,['self.archive_record["bytes"] == p["artifact"]["bytes"]','self.archive_record["sha256"] == p["artifact"]["sha256"]',
 'len(members) == p["regular_files"] == 69','p["payload_files"] == 68','binding["copied_files"] == p["payload_files"]',
 'set(members) == {prefix + name for name in files} | {bname}','sum(i.file_size for i in members.values())',
 'members[prefix+name].file_size == files[name]["bytes"]','self.stream_member(archive,members[prefix+name],files[name],destination)'
],"whole69 header,binding,expansion and complete member hashing");
contains(current,['"source/" + k:v for k,v in producer["source_records"].items()','name.startswith("source/")','expected_record(files[name], record',
 'not any(name.startswith(("child/","input/")) for name in files)','producer["absent_members"]','binding[key] is None',
 'binding["retained_compact320_verified"] is False','binding["relocated_once"] == {"input":False,"child":False}'
],"source17 exact hierarchy and actual pre-native absences");
contains(BH,['new_bytes(self.out/"source"/safe_relative(relative),body,self.out,readonly=True)'],"source reader matches actual372 writer");
ok("no source projection flattening in current reader",!current.includes('replace("/","__")')&&!current.includes("replace('/', '__')"));
contains(current,['original("receipts/host-result.json")','original("receipts/source-preflight.json")','original("receipts/current-job-binding.json")','original("metadata/current-jobs.original.json")',
 'result["failure"] == outcome["failure"]','result["native_failure"] is None','result["component_started"] is False','result["component_closed"] is False',
 'result["parent_complete_byte_authority_validated"] is False','result["native_prior_debits"] == self.spec["native_prior_debits"]',
 'result["original_parent_binding_record"],self.spec["parent"]["binding_record"]'
],"future live original metadata required without synthesis");
contains(current,['"retained_failed366_record","retained_failed366_binding_record","retained_failed366_validation"','require(result[key] is None',
 'result["retained_failed366_authenticated"] is False','result["retained_audit_authenticated"] is False','result["canonical_ledger_written"] is False'
],"precise unfinished retained route preserved");
contains(current,['exported == producer["original_binding_export_report"]','exported["missing_originals"] == producer["host_binding_export"]["members"]',
 'expected_record(binding["observed_original_component_bindings_export"]','producer["original_binding_export_record"]'
],"whole genuine empty binding-export identity and semantics");
ordered(current,['self.stream_member(archive,members[prefix+name],files[name],destination)','result,_ = original("receipts/host-result.json")',
 'self.current372_authenticated = True','self.full34_record = files[whole]','self.current372_validation_record = new_json(',
 'h.TimedSeekReader(stream,files[whole]["bytes"],self.remaining)','self.authenticate_retained_full34(reader)',
 'self.parent_authenticated and self.failed366_authenticated and self.audit_authenticated'
],"current372 completion before virtual369 and native gate");
ok("whole369 never copied",current.includes('selected = set(files) - {whole}')&&current.includes('if name in selected else None'));
contains(current,['"current372_artifact":p["artifact"],"whole_current372_record":self.archive_record',
 '"retained_full34_artifact":self.spec["parent"]["artifact"],"retained_full34_record":files[whole]',
 '"whole369_materializations":0','"old369_endpoint_requests":0','"native_acceptance_claimed":False'
],"current372 and retained369 receipt roles distinct");
const repaired=P["fa7e30265ab84b2678b99778f26fa381f219847d"].body;
let oldRetained=block(repaired,"authenticate_parent");
oldRetained=oldRetained.replace("def authenticate_parent(self,path):","def authenticate_retained_full34(self,path):")
 .replace('self.archive_record["bytes"]','self.full34_record["bytes"]')
 .replace('self.archive_record["sha256"]','self.full34_record["sha256"]')
 .replace("Whole current full34 primary must authenticate first","Exact retained full34 member must authenticate first")
 .replace('"whole_current_record":self.archive_record','"whole_current_record":self.full34_record')
 .replace("receipts/current-full34-parent-validation.json","receipts/retained-full34-validation.json");
ok("retained369 validator exact six view substitutions",retained===oldRetained);
for(const name of ["authenticate_retained_failed366","authenticate_retained_audit","read_nested_compact","component_binding"])
 ok("literal inherited method "+name,block(H,name)===block(repaired,name));
ok("binding exporter entirely unchanged",exp===block(BH,"export_original_component_bindings",0));
contains(exp,[S.host_binding_export.schema,'"FOUNDATION93_HOST_BINDING"','8900000000','"native_raw_members_added": 0','"missing_originals_synthesized": 0','"provider_requests": 0'],"literal selected export schema with zero added native members");
ok("49native plus2bindings literal",S.output_raw_contract.native_success_files===49&&S.output_raw_contract.separate_host_binding_files===2&&same(S.output_raw_contract.native_stage_names,["01-compile","02-replay","03-audit","04-compile","05-replay","06-audit"]));
contains(execute,['self.component.CompactInput(self.scope,binding)','prepared.authenticate().materialize_runtime()','self.component.FoundationFull93(self.scope,self.scope_raw,active,active_raw,prepared)',
 'protected=self.g.file_record(outer,self.spec["current372"]["artifact"]["bytes"])',
 'self.g.require_identity(protected,self.spec["current372"]["artifact"],"protected sole current372 primary")',
 'gate.protected_inputs[str(outer)]=protected','gate.run()','self.gate.close_receipt(failure)'
],"literal compact25 path and separate whole-current372 protection");
ordered(execute,['prepared.authenticate().materialize_runtime()','gate.protected_inputs[str(outer)]=protected','self.component_started=True','gate.run()'],"whole outer protected before native execution");
ok("no new outer accepted-stage calls",!H.includes('gate.stage(')&&!H.includes('gate.compile('));
contains(close,['"whole_current372_record":self.archive_record','"retained_full34_record":self.full34_record','"whole369_disk_copies":0',
 '"current372_complete_byte_authority_validated":self.current372_authenticated','"original_failed372_outcome":self.current372_outcome'
],"host close current/retained role fields");
contains(collect,['p196-foundation-full93-recovery372-complete-custody-v1','art=spec["current372"]["artifact"]',
 '"current372_parent_artifact":art','"retained_full34_artifact":spec["parent"]["artifact"]',
 '"whole_current372_verified":verified','"observed_parent_validation":files.get("receipts/current372-parent-validation.json")',
 '"observed_retained_full34_validation":files.get("receipts/retained-full34-validation.json")',
 '"PARTIAL_OUTPUT_INVENTORY"','"UNVERIFIED_DIAGNOSTIC_BYTES"','"native_acceptance_claimed_by_collector":False'
],"complete or partial collection never manufactures admission");
ordered(collect,['events=sorted','export_original_component_bindings(spec,out)','for kind,current,selected','for directory,dirs,names in os.walk','record=new_json'],"early request counters and original evidence before final binding");
contains(collect,['os.rename(path,target)','path.stat().st_dev == out.stat().st_dev','fallback.append(str(path))','followlinks=False','not path.is_symlink()','time.monotonic()-started < spec["limits"]["collection_wall_seconds"]'],"bounded one-relocation custody and failure retention");
let expectedSelector=Bsel;
expectedSelector=expectedSelector.replace('PRIMARY_DIRECTORY = "p196-foundation-full93-post-full34-recovery-evidence"','PRIMARY_DIRECTORY = "p196-foundation-full93-recovery372-evidence"')
 .replace('b["schema"] == "p196-foundation-full93-post-full34-recovery-complete-custody-v1"','b["schema"] == "p196-foundation-full93-recovery372-complete-custody-v1"')
 .replace('b["whole_current_full34_verified"] is True','b["whole_current372_verified"] is True');
ok("optional selector only three route literals",Sel===expectedSelector);
ok("selector source and policy pin",same(rec(S.runtime_companion.selected_source),P[ids.selector].record)&&S.runtime_companion.selected_source.path===S.workflow.packet_directory+"/runtime_companion.py");
contains(Sel,['b["schema"] == "p196-foundation-full93-recovery372-complete-custody-v1"','b["whole_current372_verified"] is True','b["retained_compact320_verified"] is True',
 '"complete_artifact_regular_files": 3','"native_admission": False','"provider_requests": 0','"native_processes": 0','"OMITTED_NO_RUNTIME_COMPANION"','tick()\n    os.rename(stage, final)','tick()\n    output("selected", "true")'
],"three-file companion deadline and honest omission");
ok("companion1GiB180s zero proof credit",S.runtime_companion.complete_regular_files===3&&S.runtime_companion.complete_byte_cap===1073741824&&S.runtime_companion.selector_wall_seconds===180&&S.runtime_companion.new_mathematical_credit===0&&S.runtime_companion.selection_required_for_native_success===false);
ok("exact literal compact identity",same(S.runtime_companion.compact_record,S.nested356.compact_record)&&S.runtime_companion.compact_record.bytes===622486777);
contains(W,["- "+S.branch,"- "+S.workflow.active_path,"timeout-minutes: 90",'ulimit -v 8388608','LEAN_NUM_THREADS: "1"',ids.controller,ids.spec,ids.selector,"include-hidden-files: true","compression-level: 0"],"workflow isolated source pins and finite resource caps");
ok("old active path never triggered",!W.includes(BS.workflow.active_path));
ordered(W,["id: native","id: collect","id: primary","id: runtime_compact","name: Upload complete runtime-only companion"],"full primary preservation precedes optional companion");
contains(W,["steps.primary.outcome == 'success' && steps.collect.outcome == 'success'","PRIMARY_ARTIFACT_ID:","PRIMARY_ARTIFACT_DIGEST:","continue-on-error: true","timeout --signal=TERM --kill-after=3s 180s","timeout-minutes: 5","/retained/compact320.zip","/primary-artifact-bindings.original.json","/selection.json"],"small three-root optional upload contract");
ok("both optional steps continue on error",(W.match(/continue-on-error: true/g)||[]).length===2);
ok("failed372 adds no native debit",S.counts.old_full93_native_stages===0&&same(S.output_raw_contract.past372_native_debit,{wall_seconds:0,cpu_seconds:0}));
auth(input.alias_component_review,"held completed alias component review");
ok("existing93 review retained",input.alias_component_review.record.computed_git_blob==="56defc33467bc512843e7a2771fecaa33049b655");
ok("all actual/fixture/provider/native and old-gate operations zero",Object.values(input.operations).every(v=>v===0));
const failed=checks.filter(x=>!x.pass);
return {schema:"p196-full93-current372-independent-source-checks-v1",status:failed.length?"FAIL_SOURCE_CHECKS":"PASS_INDEPENDENT_SOURCE_ONLY",
 selected:ids,source_package_record:sourceIdentity,checks,total:checks.length,passed:checks.length-failed.length,failed,
 full_inverse:{pairs:inv.pairs.length,stages,positions},source_records:I.source_preflight_files.length,
 native_scope:{modules:2,endpoints:3,arguments:93,stages:6,parent_objects:25,parent_context:60,initial_context:64,final_objects:27,final_context:66,group_seconds:1200,prior_wall:0,prior_cpu:0},
 current372_archive_body_held:false,current372_binding_body_held:false,current372_host_result_body_held:false,
 new_native_or_actual_invocations:0,synthetic_fixtures:0,old_suite_reproductions:0,author_gate_reproductions:0,provider_requests:0,ref_mutations:0};
}
