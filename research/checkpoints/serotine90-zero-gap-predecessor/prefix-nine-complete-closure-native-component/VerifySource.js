function verifyPrefixNineNativeSource(input,U){
"use strict";
const checks=[];
const check=(condition,label,evidence=null)=>{checks.push({label,status:condition?"PASS":"FAIL",evidence});if(!condition)throw Error("Prefix9 source check failed: "+label);};
const norm=p=>({bytes:p.bytes,computed_git_blob:p.computed_git_blob??p.git_blob,sha256:p.sha256});
const stable=x=>Array.isArray(x)?x.map(stable):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x;
const same=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
const rec=raw=>U.rawIdentity(U.utf8Encode(raw,33554432));
const auth=(p,label)=>{check(typeof p.body==="string",label+" whole text");check(same(rec(p.body),norm(p.record)),label+" exact byte/Git/SHA");return p.body;};
const count=(s,x)=>s.split(x).length-1;
const compact=s=>s.replace(/\s+/g,"");
const object=p=>JSON.parse(p.body);
check(input.schema==="p196-prefix-nine-complete-native-source-input-v1","input schema");
auth(input.utility,"byte utility");
check(input.utility.record.computed_git_blob==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa","literal byte utility");
for(const name of ["inverse","reconciliation","api","input_contract","output_contract","construction_source","reconciliation_source","accounting_source","accounting","old_output_contract"])auth(input[name],name);
const inv=object(input.inverse),pool=inv.pool;
check(inv.counts.pairs===30&&inv.pairs.length===30,"complete thirty runtime pairs");
check(inv.counts.mutations===5&&inv.counts.literal_copies===25,"five mutations and twenty-five literal copies");
check(inv.counts.stages===46&&inv.counts.positions===62,"forty-six positioned stages and sixty-two positions");
check(Object.keys(pool).length===inv.counts.pooled_bodies&&inv.counts.pooled_bodies===51,"fifty-one complete pooled bodies");
for(const [git,p]of Object.entries(pool)){auth(p,"pool "+git);check(git===p.record.computed_git_blob,"pool key "+git);}
const get=git=>{check(!!pool[git],"held whole blob "+git);return pool[git].body;};
const controller=get(input.selected.controller.computed_git_blob),scope=JSON.parse(get(input.selected.scope.computed_git_blob)),inactive=JSON.parse(get(input.selected.inactive.computed_git_blob));
const oldController=get("ae5d5a23e1df193565b47ec310d34a13a94be195"),oldScope=JSON.parse(get("b120f15bda6d9932810b464267798d1a4153037b"));
const handoff=JSON.parse(get("1e9f3527946a70d62eb52fe527615c2057b8675a")),comparison=JSON.parse(get("ae2f5f1071186358ae9b9227da1c90b8aaf90f44"));
const reconciliation=object(input.reconciliation),api=object(input.api),out=object(input.output_contract),direct=object(input.input_contract),account=object(input.accounting);
let stages=0,positions=0;
for(const pair of inv.pairs){
 let forward=get(pair.before_record.computed_git_blob),states=[forward];
 check(same(rec(forward),norm(pair.before_record)),"inverse before "+pair.path);
 for(const [si,step]of pair.stages.entries()){
  stages++;check(same(rec(forward),norm(step.before_record)),"stage start "+pair.path+" "+si);
  const ps=[...step.positions].sort((a,b)=>a.offset_utf16-b.offset_utf16);let end=0;
  for(const [pi,p]of ps.entries()){
   positions++;check(p.offset_utf16>=end,"nonoverlap "+pair.path+" "+si+"/"+pi);
   check(forward.slice(p.offset_utf16,p.offset_utf16+p.before.length)===p.before,"exact old span "+pair.path+" "+si+"/"+pi);
   check(U.utf8Encode(forward.slice(0,p.offset_utf16),33554432).length===p.offset_utf8,"UTF8 position "+pair.path+" "+si+"/"+pi);
   end=p.offset_utf16+p.before.length;
  }
  for(const p of [...ps].reverse())forward=forward.slice(0,p.offset_utf16)+p.after+forward.slice(p.offset_utf16+p.before.length);
  check(same(rec(forward),norm(step.after_record)),"stage end "+pair.path+" "+si);states.push(forward);
 }
 check(forward===get(pair.after_record.computed_git_blob),"forward exact final "+pair.path);
 let reverse=forward;
 for(let si=pair.stages.length-1;si>=0;si--){
  const step=pair.stages[si],ps=[...step.positions].sort((a,b)=>a.offset_utf16-b.offset_utf16);let shift=0;
  const after=ps.map(p=>{const row={at:p.offset_utf16+shift,before:p.before,after:p.after};shift+=p.after.length-p.before.length;return row;});
  for(const p of [...after].reverse()){check(reverse.slice(p.at,p.at+p.after.length)===p.after,"inverse selected span "+pair.path+" "+si);reverse=reverse.slice(0,p.at)+p.before+reverse.slice(p.at+p.after.length);}
  check(reverse===states[si],"whole reverse stage "+pair.path+" "+si);
 }
 check(reverse===get(pair.before_record.computed_git_blob),"whole inverse restored "+pair.path);
 if(pair.kind==="LITERAL_COPY")check(pair.stages.length===0&&same(pair.before_record,pair.after_record),"literal copied body "+pair.path);
}
check(stages===46&&positions===62,"all inverse positions counted exactly once");
for(const old of inv.preserved_old_runtime){check(same(rec(get(old.computed_git_blob)),norm(old)),"preserved old runtime "+old.relative_path);}
check(inv.preserved_old_runtime.length===32,"all thirty-two donor runtime bodies preserved");
check(inv.superseded_for_this_queue.old_component.computed_git_blob==="0da7c3069c3c28a2dd873fb8503fb064957c485b","old component superseded only for this queue");
check(inv.superseded_for_this_queue.uninvoked_actual_draft.computed_git_blob==="c22ded0ac1d0937b0bc27626b94024a467d429da","old uninvoked preparation preserved");
check(inv.superseded_for_this_queue.old_actual_draft_invocations===0&&inv.superseded_for_this_queue.old_native_invocations===0,"no invented old execution");
check(inv.superseded_for_this_queue.no_whole_old_claim_equivalence===true,"no old detailed-intermediate equivalence assertion");
check(scope.schema==="p196-prefix-nine-complete-closure-strict-foundation-spec-v1","dedicated scope schema");
check(scope.status==="SOURCE_ONLY_TEN_FRESH_MODULES_NO_CURRENT_CONTEXT_OR_EXECUTION","honest selected source status");
const wanted={fresh_modules:10,new_full_endpoints:27,explicit_arguments:175,source_compiles:10,same_object_replays:10,full_audit_files:10,native_stages:30,
 retained_parent_objects:1,retained_parent_context_files:2,new_fixed_source_audit_files:20,initial_context_objects:1,initial_context_files:22,final_context_objects:11,final_context_files:32,
 accepted_dependency_compiles:0,accepted_dependency_replays:0,accepted_dependency_audits:0,infrastructure_compiles:0,canonical_ledger_entries_added:0,
 primary_explicit_arguments:175,supplemental_explicit_arguments:0,full_audit_examples:27,fresh_context_modules:5,fresh_context_endpoints:17,fresh_context_arguments:106,
 fresh_target_modules:5,fresh_target_endpoints:10,fresh_target_arguments:69,semantic_modules_including_foundation:11};
check(same(scope.counts,wanted),"exact10/27/175/30 and strict1/2 to1/22 to11/32");
check(controller.includes("COUNTS = "+JSON.stringify(wanted)),"executable counters literal");
check(same(scope.runtime,oldScope.runtime)&&scope.runtime.regular_file_count===4672,"R95 runtime literal");
check(same(scope.limits,oldScope.limits),"all old finite process and custody limits literal");
check(same(scope.native_group_caps,{wall_seconds:1200,cpu_seconds:1200}),"single cumulative group1200");
check(same(scope.prior_native_costs,{attempts:0,wall_seconds:0,cpu_seconds:0}),"new cohort prior0");
check(scope.limits.virtual_memory_bytes===8589934592&&scope.limits.one_cpu===true&&scope.limits.threads===1,"8GiB oneCPU one thread");
check(scope.limits.per_audit_wall_seconds===60&&scope.limits.cleanup_wall_seconds===3&&scope.limits.default_stack_unchanged===true,"audit60 cleanup3 unchanged stack");
check(same(scope.helpers,oldScope.helpers),"literal strict stage and exporter helpers");
check(scope.helpers[0].record.git_blob==="c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a"&&scope.helpers[1].record.git_blob==="690777b2d99c3ea6284581dbe5f4f1c423d58e91","exact inherited helper pins");
check(same(scope.foundation,oldScope.foundation)&&same(scope.foundation_context,oldScope.foundation_context)&&same(scope.foundation_authority,oldScope.foundation_authority),"unchanged one accepted Foundation authority and source/object pair");
check(scope.foundation.source.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2"&&scope.foundation.object.git_blob==="63f80c5d3211e3835241337b7622593246519fb3","exact Foundation source/object identities");
check(Object.keys(scope.foundation_context).length===2&&!Object.keys(scope.foundation_context).some(x=>x.endsWith(".ilean")),"Foundation exactly source/object, no invented ilean");
check(scope.authority_files.length===5&&same(scope.authority_files.slice(0,3),oldScope.authority_files.slice(0,3)),"three historical Foundation authority bodies literal");
check(scope.authority_files[3].record.git_blob==="1e9f3527946a70d62eb52fe527615c2057b8675a"&&scope.authority_files[4].record.git_blob==="ae2f5f1071186358ae9b9227da1c90b8aaf90f44","frozen smaller handoff and comparison");
check(controller.includes('"p196-root179-critical-ancestry3-foundation-authority-v1"'),"historical Foundation schema not relabeled");
check(controller.includes('len(root["retained_context"]) == 60')&&controller.includes('len(peer["final25_objects"]) == 25'),"original authority is complete historical25/60");
check(controller.includes('for relative, expected in s["foundation_context"].items():'),"only selected Foundation pair restored");
check(controller.includes('len(self.objects) == 1 and len(self.context_fixed) == 1'),"copy-only initial1/2 gate");
const all=[...handoff.preexisting_context,...handoff.modules],names=scope.targets.map(x=>x.module);
check(all.length===10&&same(all.map(x=>x.module),names),"all literal owner modules selected");
check(same(handoff.topological_import_order,scope.dependency_closure.native_topological_order),"owner complete topological order");
check(same(scope.dependency_closure.new_context_modules,names.slice(0,5))&&same(scope.dependency_closure.new_target_modules,names.slice(5)),"distinct5context and5target sets");
check(same(scope.dependency_closure.nodes,[scope.foundation.module,...names]),"eleven semantic nodes including copied Foundation");
const available=new Set([scope.foundation.module]);let endpointTotal=0,argumentTotal=0;const contextTotals={endpoints:0,args:0},targetTotals={endpoints:0,args:0},allEndpointNames=[];
function binders(header,prefix){
 check(header.startsWith(prefix),"literal header prefix "+prefix);
 let i=prefix.length,args=[];while(/\s/.test(header[i]??""))i++;
 while(header[i]==="("){const start=i;let depth=0;do{if(header[i]==="(")depth++;if(header[i]===")")depth--;i++;if(i>header.length)throw Error("Unclosed source binder");}while(depth);
  const inside=header.slice(start+1,i-1),colon=inside.indexOf(":");check(colon>0,"typed explicit binder "+prefix);
  const type=inside.slice(colon+1).trim();for(const name of inside.slice(0,colon).trim().split(/\s+/))args.push({name,type});
  while(/\s/.test(header[i]??""))i++;
 }return {args,rest:header.slice(i)};
}
for(let i=0;i<scope.targets.length;i++){
 const row=scope.targets[i],m=all[i],source=get(row.git_blob),audit=get(row.audit.git_blob);
 check(source===m.source.raw&&same(rec(source),norm(m.source.pin)),"literal owner source "+row.module);
 check(audit===m.imported_audit.raw&&same(rec(audit),norm(m.imported_audit.pin)),"literal owner full audit "+row.module);
 check(same(row.source,{path:row.source.path,...m.source.pin})&&same(row.audit,{path:row.audit.path,...m.imported_audit.pin}),"source and audit record keys "+row.module);
 check(same([...source.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),row.imports),"actual imports "+row.module);
 check(row.imports.every(x=>x==="Std"||available.has(x)),"all dependencies earlier or Foundation "+row.module);
 check(same([...audit.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),[row.module]),"audit imports its actual module "+row.module);
 check(row.classification==="NEW_SOURCE"&&row.prior_native_attempts===0&&row.source_native_acceptance===null,"no inherited acceptance "+row.module);
 check(row.closure_role===(i<5?"PREEXISTING_SOURCE_CURRENT_OBJECT_UNBOUND":"PREFIX_NINE_TARGET_SOURCE"),"fresh role "+row.module);
 check(row.supplemental_statements.length===0&&row.supplemental_explicit_arguments===0,"no hidden supplemental interface "+row.module);
 check(row.source_axiom_query_status==="ALL_PUBLIC_ENDPOINTS_QUERIED"&&same(row.source_axiom_endpoints,row.endpoints)&&same(row.audit_axiom_endpoints,row.endpoints),"all full source/audit queries "+row.module);
 check(same([...source.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),row.source_print_names),"actual source print names "+row.module);
 check(same([...audit.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),row.endpoints),"actual audit print names "+row.module);
 check((audit.match(/^example(?:\s|$)/gm)||[]).length===row.audit_examples&&row.audit_examples===m.endpoints.length,"complete audit example count "+row.module);
 check(row.context_source===row.module.replace(/\./g,"/")+".lean"&&row.context_object===row.module.replace(/\./g,"/")+".olean","exact context source/object paths "+row.module);
 check(row.context_audit==="ImportedAudits/PrefixNine"+String(i+1).padStart(2,"0")+".lean","unique selected audit context path "+row.module);
 if(i<5){const old=oldScope.targets[i];check(old.module===row.module&&old.git_blob===row.git_blob&&old.audit.git_blob===row.audit.git_blob,"literal old context pair "+row.module);}
 let rowArgs=0;
 for(let j=0;j<row.full_statements.length;j++){
  const st=row.full_statements[j],e=m.endpoints[j],name=e.qualified_name??e.name,short=name.split(".").pop();
  check(st.endpoint===name&&row.endpoints[j]===name,"full endpoint identity "+name);
  check(st.public_header===e.header.trimEnd()&&count(source,st.public_header+st.public_header_delimiter)===1,"exact public header "+name);
  const p=binders(st.public_header,"theorem "+short);
  check(same(p.args,st.arguments)&&same(p.args.map(x=>x.name),e.arguments)&&st.explicit_arguments===e.arity&&p.args.length===e.arity,"all explicit types/order "+name);
  check(p.rest.startsWith(":")&&compact(p.rest.slice(1))===compact(e.return_type),"complete source return "+name);
  check(count(audit,st.full_block)===1&&count(audit,st.full_header+st.header_delimiter)===1,"whole imported example "+name);
  const forall=st.full_type_form==="EXPLICIT_FORALL_WHOLE_THEOREM";
  const a=binders(st.full_header,forall?"example : ∀":"example");
  check(same(a.args.map(x=>({name:x.name,type:compact(x.type)})),p.args.map(x=>({name:x.name,type:compact(x.type)}))),"complete imported binder types "+name);
  check(a.rest.startsWith(forall?",":":")&&compact(a.rest.slice(1))===compact(st.return_type),"complete imported return "+name);
  const call=forall?"@"+name:"exact "+name+" "+e.arguments.join(" ");
  check(st.full_call===call&&count(st.full_block,call)===1,"full theorem application "+name);
  check(st.full_block===st.full_header+" :="+(forall?" "+call:" by\n  "+call),"exact imported audit term form "+name);
  check(st.audit_git_blob===row.audit.git_blob,"audit source identity "+name);
  check(row.source_print_names[j]===short||row.source_print_names[j]===name,"source query resolves exact endpoint "+name);
  rowArgs+=e.arity;allEndpointNames.push(name);
 }
 check(rowArgs===row.audit_explicit_arguments&&rowArgs===row.primary_explicit_arguments,"per-module explicit argument accounting "+row.module);
 check(same(row.audit_example_arities,row.full_statements.map(x=>x.explicit_arguments)),"per-example arities "+row.module);
 endpointTotal+=row.endpoints.length;argumentTotal+=rowArgs;
 const totals=i<5?contextTotals:targetTotals;totals.endpoints+=row.endpoints.length;totals.args+=rowArgs;
 available.add(row.module);
}
check(endpointTotal===27&&argumentTotal===175&&new Set(allEndpointNames).size===27,"exact27 distinct endpoints175 arguments");
check(contextTotals.endpoints===17&&contextTotals.args===106&&targetTotals.endpoints===10&&targetTotals.args===69,"exact context17/106 target10/69 split");
check(same(scope.targets.map(x=>x.audit_example_arities),[[6,3,7,6,6,7],[6,6,7],[10,4,2],[6],[7,7,8,8],[5,7],[8],[5,5,6],[6],[5,7,15]]),"literal complete module arity table");
const olds=comparison.old_core.endpoints.at(-1),news=comparison.new_core.endpoints.at(-1);
check(same(comparison.new_core,handoff.modules.at(-1)),"comparison binds whole selected core source/audit");
check(olds.arity===15&&news.arity===15&&same(olds.arguments,news.arguments),"same full15 argument names");
check(olds.header.replace("actual_precenter_six_palindrome_cut_lt_thirteen","actual_precenter_six_palindrome_cut_lt_nine").replace("cut < 13","cut < 9")===news.header,"full15 unchanged premises and strengthened result only");
check(same(reconciliation.full15.exact_same_arguments,scope.targets.at(-1).full_statements.at(-1).arguments),"reconciliation full15 types literal");
check(scope.targets.every(x=>!x.module.includes("ActualElevenOlderThirdNineColumnStop")),"full24 attachment excluded");
check(scope.targets.every(x=>!x.module.includes("GroupThreeCutEight")),"newer future-cut modules excluded");
check(same(scope.source_control.excluded_modules,handoff.excluded_from_this_scope),"literal exclusions retained");
check(scope.source_control.mathematical_source_changes===0&&scope.source_control.audit_source_changes===0&&scope.source_control.old_review_or_proof_reexecutions===0,"no reauthoring or historical suite rerun");
check(scope.fixed_input_files.length===20&&new Set(scope.fixed_input_files.map(x=>x.path)).size===20,"twenty exact new source/audit files");
check(same(scope.fixed_input_files,scope.targets.flatMap(r=>[r.source,r.audit])),"fixed source/audit inventory matches targets");
check(scope.dependency_closure.initial_context_paths.length===22&&new Set(scope.dependency_closure.initial_context_paths).size===22,"unique initial22 project files");
check(scope.dependency_closure.final_object_paths.length===11&&new Set(scope.dependency_closure.final_object_paths).size===11,"eleven final object paths");
check(scope.dependency_closure.old_native_stages===0&&scope.dependency_closure.unbound_context_objects_restored===0,"no absent old-object restoration");
const engine=get("c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a"),exporter=get("690777b2d99c3ea6284581dbe5f4f1c423d58e91");
check(engine.includes('if module == "Std":')||engine.includes('if imported == "Std":')||engine.includes('== "Std"'),"literal engine handles Std runtime dependency");
check(scope.dependency_closure.runtime_imports.length===1&&scope.dependency_closure.runtime_imports[0].from===scope.targets[0].module&&scope.dependency_closure.runtime_imports[0].relative_path==="runtime/toolchain/lib/lean/Std.olean","Std is runtime, not a restored project object");
function method(raw,name){const re=new RegExp("^    def "+name.replace(/[.*+?^$()|[\]\\]/g,"\\$&")+"\\(","m"),at=raw.search(re);check(at>=0,"method exists "+name);let tail=raw.slice(at);let cut=tail.slice(1).search(/\n(?:    def |def |if __name__)/);return cut<0?tail:tail.slice(0,cut+1);}
for(const name of ["export","measured_costs","observed_compiler"])check(method(controller,name)===method(oldController,name),"literal inherited method "+name);
check(method(controller,"remaining")===method(oldController,"remaining").replaceAll("Long-nine complete closure","Prefix-nine complete closure"),"unchanged cumulative finite budget algorithm");
check(count(controller,"self.stage(number, kind, row, \"NEW_SOURCE\")")===1&&controller.includes('for kind in ("compile", "replay", "audit"):'),"only selected native triple loop");
check(count(controller,'self.observed_compiler("before-native")')===1&&count(controller,'self.observed_compiler("after-native")')===1,"two real compiler observations");
check(controller.includes('observations["compile"] == observations["audit"]'),"source and imported full-audit axioms agree after replay");
check(controller.includes('"canonical_replay_key": None')&&controller.includes('"ledger_written": False')&&controller.includes('"canonical_ledger_written": False'),"no invented canonical credit");
check(controller.includes('self.protected_unchanged(full=True)')&&count(controller,"self.remaining()")>=2,"protected inputs and finite-budget final gates");
check(controller.includes('len(initial) == 22 and len(self.objects) == 1'),"executable initial1/22 guard");
check(controller.includes('len(self.accepted) == 10 and len(self.objects) == 11 and len(final) == 32')&&controller.includes('len(self.stage_records) == 30'),"executable final10 new modules11/32 and30 stages");
check(controller.includes('"context_module_count": 5, "context_full_endpoint_count": 17, "context_explicit_arguments": 106')&&controller.includes('"target_module_count": 5, "target_full_endpoint_count": 10, "target_explicit_arguments": 69'),"distinct context/target acceptance reports");
check(controller.includes('"completed_prefix_requires_separate_root_and_peer_admission": failure is not None')&&controller.includes('"partial_object_presence_is_not_acceptance": True'),"honest partial failure and prefix status");
check(!/\b(?:requests|urllib|subprocess|socket)\b/.test(controller),"new controller adds no network or alternate process runner");
check(!controller.includes("long-nine")&&!controller.includes("LONG_NINE")&&!controller.includes("LongNine"),"no stale operational old-cohort identifiers");
const cur=["source_commit","base_commit","run_id","job_id","attempt","workflow_name","job_name","root_input_review","current_host_source_review","input_root","runtime_root","whole_current_carrier_custody","current_carrier_record","foundation_copy_receipt_record"];
for(const key of cur)check(inactive[key]===null,"inactive current field "+key);
check(Object.keys(inactive).filter(x=>inactive[x]===null).length===14,"exact fourteen unbound current activation fields");
check(inactive.state==="INACTIVE_SOURCE_ONLY_NO_CURRENT_FOUNDATION_COPY_OR_EXECUTION"&&inactive.schema==="p196-prefix-nine-complete-closure-run-binding-v1","inactive gate state");
check(inactive.supplier_mode==="COPY_ONE_FOUNDATION_BUILD_FIVE_CONTEXT_FIVE_TARGETS","new isolated supplier mode");
check(same(norm(inactive.controller_record),input.selected.controller)&&same(norm(inactive.scope_record),input.selected.scope),"dependent selected scope/controller pins");
for(const key of ["future_current_execution","future_carrier_authority","future_foundation_copy","future_current_context_authority"])check(scope[key]===null,"fixed scope future field "+key);
check(controller.includes('binding["state"] == "ROOT_BOUND_EXACT_FOUNDATION_COPY_FOR_PREFIX_NINE_CLOSURE"'),"no native dispatch from inactive template");
check(controller.indexOf("check_binding(binding, spec)")<controller.indexOf("class PrefixNineCompleteClosure"),"binding gate defined before gate class");
const raw=[],plan=[];
for(let i=0;i<10;i++)for(let j=0;j<3;j++){
 const kind=["compile","replay","audit"][j],name=String(3*i+j+1).padStart(2,"0")+"-"+kind;plan.push(name);
 for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])raw.push("stages/"+name+"/"+tail);
 raw.push("stage-inputs/"+name+".json","stage-results/"+name+".json");
}
for(const phase of ["before-native","after-native"]){const n="compiler-"+phase;for(const t of ["started.json","process-result.json","stdout.bin","stderr.bin"])raw.push("stages/"+n+"/"+t);raw.push(n+".json");}
raw.push("prefix-nine-foundation-validation.json","prefix-nine-complete-closure-acceptance.json","attempt-result.json");
check(raw.length===193&&new Set(raw).size===193,"193 complete unique prospective originals");
check(same(scope.output_contract.native_stage_prefixes,plan),"exact30 stage prefix contract");
check(same(out.full_success_raw_members,raw)&&out.full_success_raw_count===193,"output contract exact193 member map");
check(same(account.prospective_native_member_names,raw)&&account.prospective_native_raw_count===193,"reused generic accounting exact selected family");
check(same(out.counts,scope.counts)&&same(api.counts,scope.counts),"API/output counters exact");
check(out.compiler_observations===2&&out.stage_plan.length===30,"two compiler observations and30 native stages");
check(out.context_epochs.copied.objects===1&&out.context_epochs.copied.files===2&&out.context_epochs.initial.objects===1&&out.context_epochs.initial.files===22&&out.context_epochs.final.objects===11&&out.context_epochs.final.files===32,"source output epoch cardinalities");
check(scope.exporter_limits.raw_export_max_files===193&&scope.exporter_limits.raw_export_chunk_bytes===32768,"finite raw export193 and32KiB chunks");
check(controller.includes("len(self.raw_exporter.completed) == 193")&&controller.includes('not self.raw_exporter.missing_members'),"success requires complete real originals");
check(out.decoder.literal_generic_decoder.computed_git_blob==="f0b23dd08e96aaad9b3dd705396340ac211bfee1"&&out.decoder.per_file_recovery_bound_bytes===8388608&&out.decoder.invocations===0,"unchanged uninvoked decoder8MiB bound");
check(out.future_outer.no_outer_host_authored===true&&out.future_outer.current_binding_export_schema===null,"outer host and export namespace remain unbound");
check(direct.exact_direct_files.length===3&&direct.exact_direct_files.filter(x=>x.record===null).length===1,"exact two Foundation files plus genuine future copy receipt");
check(direct.current_copy.schema==="p196-prefix-nine-complete-closure-foundation-copy-v1"&&direct.current_copy.current_whole_body===null&&direct.current_copy.current_record===null,"honest future Foundation copy protocol");
check(direct.current_copy.never_synthesized===true&&direct.no_old25_or31_context_import===true,"no fabricated copy or old context installation");
check(direct.entry.class==="PrefixNineCompleteClosure"&&direct.entry.cli.startsWith("prefix_nine_complete_closure.py "),"new literal component entry");
check(input.exact_runtime_readbacks.length===30&&input.exact_runtime_readbacks.every(x=>x.readback===true),"thirty exact Git runtime readbacks");
check(new Set(inv.selected_runtime.map(x=>x.path)).size===30&&inv.selected_runtime.every(x=>!x.path.startsWith(".github/")&&!x.path.includes("..")),"exact safe inactive runtime publication set");
for(const row of inv.selected_runtime){check(input.exact_runtime_readbacks.some(r=>r.path===row.path&&same(r.record,row.record)),"runtime source readback "+row.path);}
check(same(direct.source_only_runtime_files.map(x=>x.relative_path),inv.selected_runtime.map(x=>x.path)),"input contract runtime path map exact");
check(same(api.full15_same_caller,reconciliation.full15),"API full15 correspondence complete");
check(input.operations.native_invocations===0&&input.operations.actual_reader_invocations===0&&input.operations.decoder_invocations===0&&input.operations.synthetic_fixture_invocations===0,"no native/current actual or synthetic invocation");
check(input.operations.old_source_gate_reruns===0&&input.operations.provider_original_requests===0&&input.operations.archive_requests===0&&input.operations.ref_mutations===0&&input.operations.activation===0,"no old suite, originals, archive, ref or activation operation");
for(const [key,v]of Object.entries(input.current))check(v===null,"all current source input fields null "+key);
return {schema:"p196-prefix-nine-complete-native-source-checks-v1",status:"PASS_SOURCE_ONLY_TEN_FRESH_FULL27_175",
 counts:{checks:checks.length,passed:checks.length,failed:0,runtime_files:30,pairs:30,stages:46,positions:62,context_modules:5,context_full_endpoints:17,context_arguments:106,
 target_modules:5,target_full_endpoints:10,target_arguments:69,fresh_modules:10,full_endpoints:27,arguments:175,native_stages:30,prospective_raw_originals:193},
 selected:input.selected,source_handshake:{handoff:"1e9f3527946a70d62eb52fe527615c2057b8675a",comparison:"ae2f5f1071186358ae9b9227da1c90b8aaf90f44"},
 checks,qualifications:["Source-only; Lean elaboration, kernel replay and imported audits remain pending.","The old11-module packet and uninvoked actual-controls draft are superseded only for this queue and remain preserved.","The full15 caller is identical; cut<9 is the selected conditional result. Old detailed intermediates are not all restated.","Three zero8 imported examples use complete explicit forall types and exact whole theorem terms.","No full24 attachment, old project context, native success fixture or actual-output reconstruction is included."],
 actual_execution:null,actual_native_result:null,operations:input.operations};
}