return function reviewFinal39Composition(H,T,inputRaw,R){
"use strict";
const I=JSON.parse(inputRaw),C={},a=(x,k)=>{if(!x)throw Error(k);C[k]=(C[k]||0)+1;},eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y),clone=x=>JSON.parse(JSON.stringify(x));
for(const [role,pin]of Object.entries(I.roles))a(typeof R[role]==="string"&&eq(H.pin(R[role]),pin),"input_whole_identity");
const S=JSON.parse(R.selection),P=JSON.parse(R.plan),Cfg=JSON.parse(R.config),Pub=JSON.parse(R["publisher-config"]),OP=JSON.parse(R["before-plan"]),OC=JSON.parse(R["before-config"]),X=JSON.parse(R.correspondence),Tr=JSON.parse(R["origin-transport"]),Actual=JSON.parse(R["tools-ACTUAL"]),ctx=JSON.parse(R["origin-context"]),coreMap=JSON.parse(R["core-test-map"]);
const make=new Function(R.composer)(),out=make(H,R["before-plan"],R["before-config"],S);
a(out.plan.body===R.plan&&out.config.body===R.config&&eq(out.plan.identity,H.pin(R.plan))&&eq(out.config.identity,H.pin(R.config)),"exact_constructor_outputs");
a(eq(S.target,{commit:Actual.target.commit,tree:Actual.target.tree})&&S.target_files===Actual.target.files&&Actual.target.files===112010,"exact_current_actual_target");
a(eq(S.physical_adoption,H.pin(R["tools-ACTUAL"]))&&eq(P.physical_adoption,S.physical_adoption)&&eq(Cfg.physical_adoption,S.physical_adoption),"selected_physical_actual_binding");
a(eq(X.before,H.pin(X.whole_before))&&eq(X.after,H.pin(X.whole_after))&&X.whole_after===R.composer&&X.whole_inverse===true,"constructor_whole_pair");
let forward=X.whole_before;for(const s of X.spans){a(forward.split(s.before).length===2,"constructor_unique_forward_span");forward=forward.replace(s.before,s.after);}a(forward===X.whole_after,"constructor_complete_forward");
let inverse=X.whole_after;for(const s of X.spans.slice().reverse()){a(inverse.split(s.after).length===2,"constructor_unique_inverse_span");inverse=inverse.replace(s.after,s.before);}a(inverse===X.whole_before&&X.spans.length===4,"constructor_complete_inverse");
a(eq(P.extensions.slice(0,OP.extensions.length),OP.extensions)&&OP.extensions.length===9&&P.extensions.length===21&&S.new_extensions.length===12,"old_nine_new_twelve_extensions");
const pinShape=p=>p&&Number.isSafeInteger(p.bytes)&&p.bytes>=0&&/^[0-9a-f]{40}$/.test(p.git_blob)&&/^[0-9a-f]{64}$/.test(p.sha256);
const tuple=p=>[p.mode,p.type,p.git_blob,p.bytes];
const safe=p=>typeof p==="string"&&!p.startsWith("/")&&!p.includes("\\")&&!p.includes("\0")&&p.split("/").every(x=>x&&x!=="."&&x!=="..")&&H.utf8(p).length<=4096;
const leaf=p=>p&&["100644","100755","120000"].includes(p.mode)&&p.type==="blob"&&/^[0-9a-f]{40}$/.test(p.git_blob)&&Number.isSafeInteger(p.bytes)&&p.bytes>=0;
let cursor=OP.target,totalA=0;const totals={A:0,M:0,R:0},chain=[],known=new Map(),removed=new Set();
for(let i=0;i<S.new_extensions.length;i++){
 const e=S.new_extensions[i],v=JSON.parse(e.body),d=P.extensions[OP.extensions.length+i];
 a(eq(H.pin(e.body),e.identity)&&eq(d,{file:e.file,identity:e.identity,mode:"100644"})&&eq(Cfg.control_pins[e.file],e.identity),"extension_whole_and_delivery");
 a(v.schema==="p196.public-manifest-binding-cli.v1.extension"&&v.selection_status==="ROOT_SELECTED_PUBLIC_PHYSICAL_TRANSITION"&&eq(v.source,cursor)&&pinShape(v.physical_adoption),"exact_commit_tree_chain");
 const paths=new Set(),counts={A:0,M:0,R:0};
 for(const op of v.operations){
  a(["A","M","R"].includes(op.operation)&&safe(op.path)&&leaf(op.after),"typed_operation_after_and_path");
  a(!paths.has(op.path),"unique_stage_source_path");paths.add(op.path);
  if(op.operation==="A"){a(op.before===null||!Object.prototype.hasOwnProperty.call(op,"before"),"addition_explicit_absence");a(!known.has(op.path),"addition_no_selected_prior_owner");known.set(op.path,op.after);removed.delete(op.path);totalA++;}
  else{a(leaf(op.before),"whole_typed_beforeimage");if(known.has(op.path))a(eq(tuple(known.get(op.path)),tuple(op.before)),"selected_prior_afterimage_continuity");else a(!removed.has(op.path),"no_removed_owner_reuse");
   if(op.operation==="M")known.set(op.path,op.after);
   else{a(safe(op.destination)&&op.destination!==op.path&&eq(tuple(op.before),tuple(op.after)),"literal_relocation");a(!known.has(op.destination),"relocation_no_selected_destination_collision");known.delete(op.path);removed.add(op.path);known.set(op.destination,op.after);removed.delete(op.destination);}}
  counts[op.operation]++;totals[op.operation]++;
 }
 cursor=v.target;chain.push({file:e.file,identity:e.identity,source:v.source,target:v.target,operations:counts,physical_adoption:v.physical_adoption});
}
a(eq(cursor,S.target)&&totalA===4749&&totals.M===21&&totals.R===10&&I.prior_target_files+totalA===S.target_files,"exact_final_chain_and_file_count");
a(eq(P.target,S.target)&&eq(Cfg.target,S.target)&&eq(Pub.target,S.target)&&Pub.target_files===S.target_files,"all_current_target_joins");
const allowedP=new Set(["target","source_pins","control_pins","context","extensions","scope","physical_adoption"]),allowedC=new Set(["target","source_pins","control_pins","commands","physical_adoption","source_review","qualification"]);
for(const k of new Set([...Object.keys(OP),...Object.keys(P)]))if(!allowedP.has(k))a(eq(OP[k],P[k]),"unselected_plan_field_literal");
for(const k of new Set([...Object.keys(OC),...Object.keys(Cfg)]))if(!allowedC.has(k))a(eq(OC[k],Cfg[k]),"unselected_config_field_literal");
for(const k of Object.keys(OP.context))if(!["target_commit","post_baseline_origins","post_baseline_origin_profile"].includes(k))a(eq(OP.context[k],P.context[k]),"unselected_context_literal");
a(eq(P.context.post_baseline_origins,S.origin_context)&&eq(P.context.post_baseline_origin_profile,S.origin_profile)&&P.context.target_commit===S.target.commit,"exact_context_copy");
a(eq(ctx.context_fields.post_baseline_origins,S.origin_context)&&eq(ctx.context_fields.post_baseline_origin_profile,S.origin_profile)&&eq(H.pin(R["origin-context"]),S.origin_context_identity),"accepted_profile_context_literal");
a(S.origin_context.length===24&&new Set(S.origin_context.map(x=>x.path)).size===24&&S.origin_profile.schema==="p196.public-manifest.exact24-origins.v1"&&S.origin_profile.request_count===24,"exact_24_owner_domain");
const canon=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(canon).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";
a(eq(H.pin(canon(S.origin_context)),S.origin_profile.request_identity)&&S.origin_profile.request_identity.git_blob==="7b17aa6a9cd960e0cb77e612b45ae8ebf193ba1f","complete_request_digest");
for(const row of S.origin_context){a(safe(row.path)&&row.path.startsWith("research/")&&pinShape(row.identity)&&row.mode==="100644","bounded_origin_current_tuple");const o=row.post_baseline_origin;a(o.source_blob===row.identity.git_blob&&o.source_mode===row.mode&&/^[0-9a-f]{40}$/.test(o.source_commit)&&safe(o.source_path)&&o.reference_policy==="historical","exact_original_origin_tuple");}
a(eq(Tr.original_and_cc80_membership,S.origin_membership)&&Tr.owners===24&&Tr.current_whole_bodies===24&&Tr.original_role_versions===36&&Tr.exact_current_body_bytes===6605172&&Tr.runtime_unique_unowned_append_proof===null,"original_membership_separate_from_runtime_ownership");
a(Tr.from.commit==="cc80c4ad93b1c8caf73617f57ea7c84035bee68d"&&Tr.to.commit===S.target.commit&&Tr.to.tree===S.target.tree&&Tr.to.files===S.target_files,"membership_transport_endpoints");
for(const name of ["provider_before","provider_after"]){const p=Tr[name],v=JSON.parse(p.complete_provider_utf8);a(eq(H.pin(p.complete_provider_utf8),p.identity)&&eq(v,p.parsed)&&T(H,v.tree).sha===v.sha,"whole_transport_root_provider");a(v.tree.find(e=>e.path==="research")?.sha===Tr.subtree.git_tree,"literal_research_membership_transport");}
a(Tr.subtree.git_tree===I.research_tree&&Tr.to.active_Lean===I.lean_tree,"current_research_and_Lean_scope");
const tools=Actual.providers.actual_directories.tools.parsed.tree;
a(Object.keys(S.source_pins).length===15&&eq(P.source_pins,S.source_pins)&&eq(Cfg.source_pins,S.source_pins)&&eq(Pub.source_pins,S.source_pins),"exact_fifteen_source_domain");
for(const [path,pin] of Object.entries(S.source_pins)){a(path.startsWith("tools/")&&path.split("/").length===2&&pinShape(pin),"top_level_tool_pin");const e=tools.find(e=>e.path===path.slice(6));a(e&&e.type==="blob"&&["100644","100755"].includes(e.mode)&&e.sha===pin.git_blob&&e.size===pin.bytes,"exact_current_tool_membership");}
a(eq(P.control_pins,S.controls),"plan_exact_control_domain");
a(eq(H.pin(R["literal-selected-core"]),S.controls["public_manifest_rebind_core.py"])&&R["literal-selected-core"].includes('before, after = op.get("before"), op.get("after")')&&R["literal-selected-core"].includes('need(before is None and path not in replay, "Extension addition collision")'),"literal_selected_core_tuple_interface");
for(const [name,p]of Object.entries(S.controls))a(eq(Cfg.control_pins[name],p),"current_control_join");
for(const name of ["public_manifest_binding_cli.py","public_generated_manifest_binding.py"])a(eq(S.controls[name],OP.control_pins[name]),"literal_CLI_and_generated_binding");
a(coreMap.expected_cases===108&&coreMap.file_count===10&&coreMap.actual_cases===null&&S.case_count===108,"exact_unrun108_fixture_domain");
for(const f of coreMap.files){if(f.path.startsWith("tools/"))a(eq(S.source_pins[f.path],f.identity),"core_fixture_tool_identity");else a(eq(S.controls[f.path],f.identity),"core_fixture_control_identity");}
a(Cfg.commands.length===39&&eq(Cfg.commands.slice(1),OC.commands.slice(1)),"literal_other38_commands");
for(let i=0;i<39;i++)a(Cfg.commands[i].critical===(i<32)&&Cfg.commands[i].stage===OC.commands[i].stage,"literal_critical_and_final_gate_domain");
a(eq(Cfg.commands[0].argv.slice(0,4),["python3","-I","-B","-c"])&&Cfg.commands[0].argv[4].includes("suite.countTestCases()==108")&&Cfg.commands[0].argv[4].includes("result.testsRun==108")&&Cfg.commands[0].argv[4].includes("not result.skipped and not result.expectedFailures and not result.unexpectedSuccesses"),"strict_complete108_case_command");
a(eq(P.limits,OP.limits)&&eq(P.limits,{manifest_bytes:100663296,tracked_paths:120000,evidence_bytes:2147483648})&&Cfg.declared_obsolete_generated_paths.length===0,"literal_resources_and_no_deletions");
for(const k of ["map_before","original_row_counts","observed_undeclared_identity","baseline_extension_relocations"])a(eq(P.context[k],OP.context[k]),"original_preservation_context");
a(eq(Pub.maintenance_configuration,H.pin(R.config))&&eq(Pub.control_pins,Cfg.control_pins)&&eq(Pub.source_pins,Cfg.source_pins),"publisher_whole_config_identity_joins");
for(const [path,pin]of Object.entries(S.publisher_files))a(eq(Cfg.control_pins[path],pin),"publisher_delivery_pin");
for(const [role,path]of [["publisher","publish_public_outputs.py"],["publisher-tests","test_public_outputs.py"],["publisher-case-runner","run_public_publisher_cases.py"],["maintenance-controller","public_maintenance.py"]])a(eq(H.pin(R[role]),Cfg.control_pins[path]),"read_literal_publisher_control");
const pyArray=name=>JSON.parse(R.publisher.match(new RegExp("^"+name+" = (\\[[^\\n]*\\])","m"))[1]),catalog=pyArray("CATALOG"),checkpoints=pyArray("CHECKPOINTS"),stages=pyArray("STAGES"),caseNames=pyArray("CASE_NAMES");
a(eq(Pub.generated_domains.catalog,catalog)&&eq(Pub.generated_domains.checkpoints,checkpoints)&&eq(Object.keys(Pub.generated_domains).sort(),["catalog","checkpoints","references"]),"literal_output_authorities");
const refs=Pub.generated_domains.references,paths=Object.values(Pub.generated_domains).flat();
a(refs.length===3&&eq(refs,refs.slice().sort())&&paths.length===19&&new Set(paths.concat("docs/history/physical_migration.json")).size===20,"exact_twenty_output_domain");
for(const path of paths)a(safe(path)&&![".git/",".github/","lean/","tools/"].some(p=>path.startsWith(p)),"generated_output_path_scope");
a(eq(Cfg.commands.map(x=>x.stage),stages)&&stages.length===39,"literal_publisher39_phase_interface");
const methods=Array.from(R["publisher-tests"].matchAll(/^    def (test[0-9]{2}_[A-Za-z0-9_]+)\(/gm),m=>m[1]);
a(caseNames.length===32&&eq(methods,caseNames),"current32_publisher_case_names");
const runnerFiles=JSON.parse(R["publisher-case-runner"].match(/^FILES = (\{[^\n]+\})/m)[1]);
for(const [path,pin]of Object.entries(runnerFiles))a(eq(pin,S.publisher_files[path]),"same_job_case_input_files");
a(Object.keys(runnerFiles).length===4&&R["publisher-case-runner"].includes("P.control_scope(")&&R["publisher-case-runner"].includes("P.cases_scope(report,after,context)")&&R["publisher-case-runner"].includes("ALL_CASE_INPUT_BYTES_UNCHANGED"),"same_job_runner_current_producer_and_inputs");
a(Pub.manifest_bytes===100663296&&Pub.ref_writes===0&&Pub.original_endpoint_requests===0&&Pub.native_acceptance===false&&Pub.current_owner===null&&Pub.production_INPUT===null,"inert_public_publisher_scope");
a(P.remote_writes===false&&P.native_commands===false&&P.private_controllers===false&&Cfg.remote_writes===false&&P.scope.current_python_cases===null&&Cfg.source_review.actual_current_python_cases===null,"no_execution_or_authority_substitution");
const models=[],reject=(name,changeS,changeP,changeC,expected)=>{const s=clone(S),p=clone(OP),c=clone(OC);if(changeS)changeS(s);if(changeP)changeP(p);if(changeC)changeC(c);let error=null;try{make(H,JSON.stringify(p,null,2)+"\n",JSON.stringify(c,null,2)+"\n",s);}catch(e){error=String(e.message||e);}a(error===expected,"qualified_constructor_refusal");models.push({name,expected_error:expected,observed_error:error,passed:true,scope:"JavaScript constructor model only"});};
const alterExtension=(s,index,mutate)=>{const v=JSON.parse(s.new_extensions[index].body);mutate(v);s.new_extensions[index].body=JSON.stringify(v);s.new_extensions[index].identity=H.pin(s.new_extensions[index].body);};
reject("boolean case count",s=>s.case_count=true,null,null,"FINITE_CASE_COUNT");
reject("path count above120000",s=>s.target_files=120001,null,null,"ACTUAL_TARGET");
reject("missing predecessor core",s=>delete s.controls["origin_predecessor_core.py"],null,null,"CONTROLS");
reject("changed literal CLI",s=>s.controls["public_manifest_binding_cli.py"].bytes++,null,null,"LITERAL_CONTROL_public_manifest_binding_cli.py");
reject("changed runtime",s=>s.publisher_files["process_runtime.py"].bytes++,null,null,"LITERAL_RUNTIME");
reject("missing public source",s=>delete s.source_pins["tools/physical_migration.py"],null,null,"SOURCE_PINS");
reject("23 origin owners",s=>s.origin_context.pop(),null,null,"EXPLICIT_24_ORIGINS");
reject("duplicate origin path",s=>s.origin_context[1].path=s.origin_context[0].path,null,null,"EXPLICIT_24_ORIGINS");
reject("boolean request count",s=>s.origin_profile.request_count=true,null,null,"EXPLICIT_WHOLE_24_PROFILE");
reject("wrong complete request digest",s=>s.origin_profile.request_identity.bytes++,null,null,"EXPLICIT_WHOLE_24_PROFILE");
reject("changed extension body without pin",s=>s.new_extensions[0].body+=" ",null,null,"EXTENSION_WHOLE");
reject("wrong predecessor tree",s=>alterExtension(s,1,v=>v.source.tree="0".repeat(40)),null,null,"TYPED_CHAIN");
reject("wrong final tree",s=>s.target.tree="0".repeat(40),null,null,"COMPLETE_TARGET_CHAIN");
reject("extension path traversal",s=>s.new_extensions[0].file="extensions/../bad.json",null,null,"NEW_EXTENSION_PATH");
reject("duplicate extension delivery path",s=>s.new_extensions[1].file=s.new_extensions[0].file,null,null,"NEW_EXTENSION_PATH");
reject("deletion operation",s=>alterExtension(s,0,v=>v.operations[0].operation="D"),null,null,"NO_DELETIONS");
reject("raised prior manifest cap",null,p=>p.limits.manifest_bytes++,null,"RESOURCE_LIMITS");
reject("weakened critical gate",null,null,c=>c.commands[0].critical=false,"ALL_39");
return{schema:"p196.independent.final39-constructor-review.v1",status:"PASS_EXACT_INERT_CONFIGURATION_ONLY",selected_target:S.target,target_files:S.target_files,constructor:H.pin(R.composer),selection:H.pin(R.selection),plan:H.pin(R.plan),config:H.pin(R.config),publisher_config:H.pin(R["publisher-config"]),whole_constructor_forward_inverse:true,extension_chain:chain,additional_operation_counts:totals,old_extensions_retained:9,current_extensions:21,origin_owners:24,origin_request_identity:S.origin_profile.request_identity,source_files:15,required_cases:{manifest:108,publisher_same_job:32},commands:39,unchanged_commands:38,final_gates:7,selected_generated_outputs:20,limits:P.limits,conditions:Object.values(C).reduce((x,y)=>x+y,0),condition_categories:C,qualified_JS_models:models,scope:{current_target_actual_review:I.prior_actual_review,prior_core_source_proof_reused:true,prior_publisher_source_proof_reused:true,full_original24_membership_proof_by_Root_reused:true,current_research_transport_rechecked:true,actual_runtime_unowned_proof:null,actual_map_size:null,current_Python:false,publisher_Root_INPUT:null,workflow_materialization:null,ref_updates:false,original_requests:0,native_acceptance:false,main_publication:false}};
};
