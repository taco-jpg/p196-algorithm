import fs from "node:fs";
import path from "node:path";
import { createHash } from "node:crypto";
const H = text => {
  const b=Buffer.from(text,"utf8");
  return {bytes:b.length,sha256:createHash("sha256").update(b).digest("hex"),
    git_blob:createHash("sha1").update("blob "+b.length+"\0").update(b).digest("hex")};
};
function checkNative123StatusRetry(I,H){
 const C=[],ck=(name,pass)=>{C.push({name,pass:pass===true});if(!pass)throw Error(name);};
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)), pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
 const D=I.delta,core="72a5bd1a804d6eedb71deb38bef8d5dbe212c75e",base="b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012";
 ck("actual_core",I.actual.core.sha===core&&I.actual.core.tree.sha==="84d3c27196b3d708879ecea42c5f020652277e09");
 ck("sole_retired_parent",I.actual.core.parents.length===1&&I.actual.core.parents[0].sha==="a77aff52022dfb4ca1e32522c97b303bcedcea60");
 ck("bound_actual_core",I.actual.binding.parents.length===1&&I.actual.binding.parents[0].sha===core&&I.contract.reviewed_commit===core&&I.binding.source_commit===core);
 ck("eight_pairs",D.pairs.length===8&&D.baseline_source===base);
 function jsonFrames(value,frames,forward){
  let v=JSON.parse(JSON.stringify(value));const fs=forward?frames:[...frames].reverse();
  for(const f of fs){const oldKey=forward?"before":"after",newKey=forward?"after":"before";let p=v;
   for(const k of f.path.slice(0,-1))p=p[k];const k=f.path.at(-1);
   ck("frame_old_"+C.length,Object.hasOwn(p,k)===f[oldKey+"_exists"]&&(!f[oldKey+"_exists"]||eq(p[k],f[oldKey])));
   if(f[newKey+"_exists"])p[k]=f[newKey];else delete p[k];
  }return v;
 }
 for(const pair of D.pairs){
  const before=I.before[pair.file],after=I.current[pair.file];
  ck("complete_before_"+pair.file,eq(H(before),pair.before_pin));ck("complete_after_"+pair.file,eq(H(after),pair.after_pin));
  if(pair.kind==="unique-text-frames"){
   let f=before;for(const r of pair.frames){ck("unique_before_"+pair.file+"_"+C.length,f.split(r.before).length===2);f=f.replace(r.before,r.after);}
   ck("complete_forward_"+pair.file,f===after);
   let b=after;for(const r of [...pair.frames].reverse()){ck("unique_after_"+pair.file+"_"+C.length,b.split(r.after).length===2);b=b.replace(r.after,r.before);}
   ck("complete_inverse_"+pair.file,b===before);
  }else{ck("json_pair_kind_"+pair.file,pair.kind==="json-frames");ck("complete_json_forward_"+pair.file,eq(jsonFrames(JSON.parse(before),pair.frames,true),JSON.parse(after)));ck("complete_json_inverse_"+pair.file,eq(jsonFrames(JSON.parse(after),pair.frames,false),JSON.parse(before)));}
 }
 ck("exact_ten_git_paths",I.actual.diff.length===10&&I.actual.diff.every(r=>r.path.startsWith(I.prefix+"/"))&&I.actual.diff.filter(r=>!r.before).length===2);
 ck("exact_modified_names",I.actual.diff.filter(r=>r.before).map(r=>r.path.slice(I.prefix.length+1)).sort().join()===D.pairs.map(r=>r.file).sort().join());
 const adapter=I.current["git_origin_cache.py"],binding=JSON.parse(I.roles["ORIGIN_CACHE_BINDING.json"]);
 ck("single_exact_status_correction",D.pairs[0].frames.length===1&&D.pairs[0].frames[0].before==='"ACTUAL_DATA_SNAPSHOT_BOUND_RUNTIME_PENDING"'&&D.pairs[0].frames[0].after==='"ACTUAL_DATA_SNAPSHOT_BOUND"');
 ck("actual_binding_schema",binding.schema==="p196-git-origin-cache-binding-v1");
 ck("actual_binding_status",binding.status==="ACTUAL_DATA_SNAPSHOT_BOUND");
 ck("reader_exact_schema_guard",adapter.includes('self.binding["schema"] == "'+binding.schema+'"'));
 ck("reader_exact_status_guard",adapter.includes('self.binding["status"] == "'+binding.status+'"'));
 ck("no_broadened_status_allowlist",!adapter.includes("ACTUAL_DATA_SNAPSHOT_BOUND_RUNTIME_PENDING")&&adapter.includes('and self.binding["status"] == "ACTUAL_DATA_SNAPSHOT_BOUND"'));
 const before=I.before["prepare_next_history_gate.py"],after=I.current["prepare_next_history_gate.py"];
 const blocks=(s,re)=>{const ms=[...s.matchAll(re)];return new Map(ms.map((m,i)=>[m[1],s.slice(m.index,i+1<ms.length?ms[i+1].index:s.length)]));};
 const oldB=blocks(before,/^(?:def|class) (\w+)/gm),newB=blocks(after,/^(?:def|class) (\w+)/gm);
 ck("same_28_controller_callables",oldB.size===28&&eq([...oldB.keys()],[...newB.keys()]));
 for(const[n,v]of oldB)ck("literal_controller_callable_"+n,v===newB.get(n));
 const om=blocks(oldB.get("NativeGate"),/^    def (\w+)/gm),nm=blocks(newB.get("NativeGate"),/^    def (\w+)/gm);
 ck("same_seven_native_methods",om.size===7&&eq([...om.keys()],[...nm.keys()]));
 for(const[n,v]of om)ck("literal_native_method_"+n,v===nm.get(n));
 ck("strict_stage5290",eq(H(nm.get("stage")),{bytes:5290,sha256:"70080dd2d6620a526914134aa1823674e0bb9be56857b2817c4f62e409ff6edc",git_blob:"c42ff67d89c91817eccde743721f1a97c8fcdb7d"}));
 const getPins=s=>{const i=s.indexOf("INPUT_PINS=")+11,j=s.indexOf("\n}\nCONTROL_PATHS",i)+2;return JSON.parse(s.slice(i,j));};
 const op=getPins(before),np=getPins(after);
 ck("65_input_pins",Object.keys(np).length===65&&Object.keys(op).length===65);
 ck("only_cache_input_pin_changed",Object.keys(np).filter(k=>!eq(np[k],op[k])).join()==="git_origin_cache.py");
 for(const[n,p]of Object.entries(np))ck("complete_current_input_"+n,eq(H(I.roles[n]),p));
 ck("68_current_role_bindings",Object.keys(I.contract.roles).length===68&&I.actual.rolePaths.length===68);
 for(const[role,p]of Object.entries(I.contract.roles)){
  const f=p.path.slice(I.prefix.length+1),actual=I.actual.rolePaths.find(v=>v.role===role);
  ck("whole_current_role_"+role,eq(H(I.roles[f]),pin(p)));
  ck("actual_current_git_leaf_"+role,actual&&actual.leaf.sha===p.git_blob&&actual.leaf.size===p.bytes);
  ck("binding_current_role_"+role,eq(I.binding.roles[role],p));
 }
 const changedRoles=Object.keys(I.contract.roles).filter(r=>!eq(I.contract.roles[r],I.baselineContract.roles[r])).sort();
 ck("two_control_role_changes",changedRoles.join()==="controller,origin_cache_adapter");
 const sc=JSON.parse(I.current["scope.json"]),oldSc=JSON.parse(I.originalPreparedScope);
 ck("complete_prepared_scope_literal",eq(sc,oldSc));
 ck("source_and_controls_unfrozen",sc.source_commit===null&&sc.activation_base===null&&sc.root_control_review===null&&sc.independent_control_review===null);
 const scopeFrames=D.pairs.find(p=>p.file==="scope.json").frames;
 ck("only_five_freeze_fields_reset",scopeFrames.map(v=>v.path.join(".")).sort().join()===["status","source_commit","activation_base","root_control_review","independent_control_review"].sort().join());
 ck("fixed_2_5_6_123_scope",sc.new_module_count===2&&sc.new_endpoint_count===5&&sc.new_native_stages===6&&sc.old_module_count===123&&sc.targets.length===2);
 ck("literal_current_proof_origins",sc.targets.map(v=>v.source_origin_commit).join()==="eb30f5992743926c18bac411658fece69b598a22,b9a9537ecfa5052f1d74a450d69d2725ab5a6cc7");
 ck("same_whole_cache_subtree",I.actual.cachePaths.before.leaf.sha===I.actual.cachePaths.after.leaf.sha&&I.actual.cachePaths.after.leaf.sha==="fbad48e071e32969ebf59323f44c1a129c825a81");
 ck("author_discloses_prior_gap",D.prior_suite_gap.includes("omitted")&&D.prior_suite_gap.includes("status"));
 ck("historical_control_attributed",I.baselineReport.reviewed_commit===base&&I.baselineReport.checks_passed===540&&I.baselineReport.native_acceptance===false);
 ck("closed_failed_run_not_reparsed",I.failedRun.original_endpoint_requests===1&&I.failedRun.actual_parser_invocations===1&&I.failedRun.native_stages===0&&I.failedRun.archive_requests===0);
 return{schema:"p196-root95-measured-cache-status-retry-control-checks-v1",checks:C,checks_passed:C.length,checks_failed:0,native_acceptance:false,original196_status:"UNDECIDED"};
}
function checkCurrentAdapterGuards(ledger,roles,scopeText){
 const C=[],ck=(name,pass)=>{C.push({name,pass:pass===true});if(!pass)throw Error(name);};
 const bodies={...roles,"scope.json":scopeText}, parsed={};
 const J=name=>parsed[name]||(parsed[name]=JSON.parse(bodies[name]));
 ck("actual_guard_ledger_source",ledger.source_commit==="72a5bd1a804d6eedb71deb38bef8d5dbe212c75e");
 ck("complete_guard_inventory_counts",ledger.python_files===18&&ledger.local.length===59&&ledger.inventory.length===163&&ledger.members.length===322&&ledger.flows.length===11);
 for(let i=0;i<ledger.local.length;i++){
  const r=ledger.local[i],v=J(r.metadata)[r.field],code=bodies[r.adapter];
  ck("local_actual_metadata_"+i,JSON.stringify(v)===JSON.stringify(r.actual));
  ck("local_expected_literals_in_reader_"+i,r.expected_values.every(x=>code.includes(JSON.stringify(x))||code.includes("'"+x+"'")));
  const match=r.expected_values.includes(v);
  ck("local_exact_current_or_future_boundary_"+i,match===r.matches_now&&(match||r.prepared_boundary===true&&r.boundary==="FUTURE_ROOT_FREEZE"&&r.metadata==="scope.json"&&r.field==="status"&&v==="PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING"&&r.expected_values.join()==="FROZEN"));
 }
 for(let i=0;i<ledger.inventory.length;i++){const r=ledger.inventory[i];ck("exact_guard_line_"+i,bodies[r.adapter].split("\n")[r.line-1]===r.text);}
 for(let i=0;i<ledger.members.length;i++){const r=ledger.members[i];let v=J(r.metadata);for(const k of r.path)v=v[k];ck("pinned_case_metadata_status_"+i,JSON.stringify(v)===JSON.stringify(r.actual)&&JSON.stringify(v)===JSON.stringify(r.expected)&&r.matches_now===true);}
 for(let i=0;i<ledger.flows.length;i++){const r=ledger.flows[i],producer=bodies[r.adapter],consumer=bodies["prepare_next_history_gate.py"];ck("declared_status_producer_"+i,producer.includes(JSON.stringify(r.produced))||producer.includes("'"+r.produced+"'"));ck("declared_status_consumer_"+i,consumer.includes(JSON.stringify(r.produced))||consumer.includes("'"+r.produced+"'"));ck("append_base_count_"+i,r.base_count===r.plan_base_count&&r.base_count_matches===true);}
 return{schema:"p196-root95-current-adapter-guard-metadata-checks-v1",checks:C,checks_passed:C.length,checks_failed:0,descriptor_edges_attributed_to_author_and_peer:26,opaque_guards_executed:false,native_acceptance:false};
}
function checkNative123ControlReport(report,contract){
 const checks=[],C=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);},eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
 C("current_report_schema",report.schema===contract.required_report_schema);
 C("current_report_status",report.status===contract.required_status);
 C("actual_reviewed_source",report.reviewed_commit===contract.reviewed_commit&&report.reviewed_commit==="72a5bd1a804d6eedb71deb38bef8d5dbe212c75e");
 for(const k of ["new_module_count","new_endpoint_count","old_module_count","new_native_stages","legacy_module_count","legacy_graft_count","target_descriptor_sha256"])C("fixed_contract_"+k,report[k]===contract[k]);
 for(const[k,v]of Object.entries(contract.required_literals))C("required_literal_"+k,eq(report[k],v));
 for(const k of contract.required_positive_fields)C("required_positive_"+k,Number.isInteger(report[k])&&report[k]>0);
 for(const k of contract.required_nonempty_fields)C("required_nonempty_"+k,typeof report[k]==="string"&&report[k].trim().length>0);
 C("reviewer_excludes_runtime_author",typeof report.reviewer==="string"&&!report.reviewer.includes("/root/native117_retry")&&!report.reviewer.startsWith("Native117"));
 for(const[role,pin]of Object.entries(contract.roles))C("full_role_binding_"+role,eq(report[role],pin));
 if(Object.hasOwn(report,"native_acceptance"))C("no_native_acceptance_claim",report.native_acceptance===false);
 return{schema:"p196-native123-report-contract-checks-v1",checks_passed:checks.length,checks_failed:0,checks};
}
const read=n=>fs.readFileSync(new URL(n,import.meta.url),"utf8");
if(!process.argv[2]) throw Error("Provide a directory containing complete INPUTS.json references named ref001.txt, ref002.txt, etc.");
const manifest=JSON.parse(read("INPUTS.json")),B={};
for(const r of manifest.refs){const s=fs.readFileSync(path.join(process.argv[2],r.id+".txt"),"utf8"),p=H(s);if(p.bytes!==r.bytes||p.sha256!==r.sha256||p.git_blob!==r.git_blob)throw Error("Reference pin "+r.id);B[r.id]=s;}
const T=k=>B[manifest.aliases[k]],J=k=>JSON.parse(T(k));
const I={prefix:manifest.prefix,delta:J("delta"),before:Object.fromEntries(manifest.paired_files.map(n=>[n,T("before:"+n)])),current:Object.fromEntries(manifest.paired_files.map(n=>[n,T("current:"+n)])),roles:Object.fromEntries(manifest.role_files.map(n=>[n,T("role:"+n)])),contract:J("contract"),binding:J("binding"),originalPreparedScope:T("originalPreparedScope"),baselineContract:J("baselineContract"),baselineReport:J("baselineReport"),failedRun:J("failedRun"),actual:JSON.parse(read("ACTUAL_GIT_BINDINGS.json"))};
const delta=checkNative123StatusRetry(I,H),guards=checkCurrentAdapterGuards(J("authorGuardLedger"),I.roles,I.current["scope.json"]);
const report=JSON.parse(read("ROOT_CONTROL_REVIEW.json")),contract=checkNative123ControlReport(report,I.contract);
if(report.checks_passed!==delta.checks_passed+guards.checks_passed)throw Error("Independent count mismatch");
process.stdout.write(JSON.stringify({checks_passed:report.checks_passed,checks_failed:0,components:{delta:delta.checks_passed,guards:guards.checks_passed},report_contract_checks:contract.checks_passed,whole_references:manifest.refs.length,native_acceptance:false,original196_status:"UNDECIDED"},null,2)+"\n");
