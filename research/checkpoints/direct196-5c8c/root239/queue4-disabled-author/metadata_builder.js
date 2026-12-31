return function build(I,H){
const clone=x=>JSON.parse(JSON.stringify(x)),doc=x=>JSON.parse(x.body),artifact=x=>{const body=JSON.stringify(x,null,2)+"\n";return{body,pin:H.pin(body)}};
const need=(x,m)=>{if(!x)throw Error(m)},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const oldC=doc(I.old_config),oldG=doc(I.old_guard),oldS=doc(I.old_selection),oldM=doc(I.old_map),oldP=doc(I.old_provider_plan),closure=doc(I.source_closure);
const outcome=doc(I.queue3_outcome),names=["Four","Two","First","Last","Low"];
const root="/workspace/scratch/5c8c105226cc/fixed_five_native_queue4_v1",context="/workspace/scratch/5c8c105226cc/local_firstentry_646137_v2/contexts/fixed_five4_v1";
const formats=["SELECTED_PIN_REPORT","NESTED_SELECTED_GIT_IDS_FAILED_PACKET","SELECTED_FAILURES_PACKET","SELECTED_FAILURES_PACKET","SELECTED_PIN_REPORT"];
const targets=names.map((n,i)=>{
 const x=I.targets[n],spec=doc(I.specs[n]),peer=doc(x.peer),prefix="inputs/targets/"+String(i+1).padStart(2,"0")+"_"+x.source.pin.git_blob.slice(0,8)+"/",files={};
 for(const [role,key,file]of [["source","source","SOURCE.lean.txt"],["imported_axiom","imported","IMPORTED.lean.txt"],["audit","full","FULL.lean.txt"],["plan","plan","ORIGINAL_PLAN.json"],["peer","peer","SOURCE_PEER.json"]])files[role]={path:prefix+file,pin:x[key].pin};
 files.spec={path:prefix+"TARGET.json",pin:I.specs[n].pin};
 return{module:spec.module,source:x.source.pin,full:x.full.pin,imported:x.imported.pin,source_plan:x.plan.pin,source_peer:x.peer.pin,source_peer_status:peer.status,source_peer_schema:peer.schema,source_peer_format:formats[i],events:spec.ordered_native_events,queue_dependencies:i===3?[I.targets.First.source.pin.git_blob]:[],files,spec};
});
const sources=targets.map(t=>t.source.git_blob),providers=clone(I.native_provider_rows),overlays=[];
for(const [m,r]of Object.entries(providers)){const original=closure.providers[m];if(!eq(r,original)){const a=clone(r),b=clone(original);delete a.status;delete a.authority;delete b.status;delete b.authority;need(eq(a,b),"Only status and original authority overlay permitted: "+m);overlays.push({module:m,source_plan_row:original,native_row:r,qualification:"Literal already-used native dependency row; source/object/audit/contracts/imports unchanged."});}}
need(Object.keys(providers).length===89&&overlays.length===2,"exact89 and two historical authority representations");
const P={...clone(closure),schema:"p196.root972.fixed-five-exact-provider-plan.v1",status:"DISABLED_EXACT89_ORIGINAL_CUSTODY_BOUND",providers,pending_providers:{},pending_provider_count:0,local_four_gate_provider_count:6,
 initial_context_files:193,native_metadata_overlays:overlays,source_closure:I.source_closure.pin,source_closure_packet:I.source_closure_packet,
 original_provider_rows_preserved:83,all_original_source_object_pairs_preserved:true,provider_replay_allowed:false};
const Pa=artifact(P);
const files=new Map();
function add(path,pin,role){const item={path,pin,role,mode:420,operation:"ADD_NEW_FIXED_QUEUE4_ROOT_FILE"},old=files.get(path);need(!old||eq(old.pin,pin),"input path conflict "+path);if(!old)files.set(path,item);return{path,pin};}
const controls=new Set(["CONFIG.local.json","controls/queue_runner.py","controls/queue_policy.py","controls/queue_authority.py","controls/queue_finalizer.py","inputs/QUEUE_SELECTION.json","inputs/PROVIDER_PLAN.json","inputs/authority_rebind/FIXED_QUEUE_AUTHORITY.json"]);
const omitted=[];
for(const r of oldM.files){
 if(controls.has(r.path)||r.path.startsWith("inputs/targets/"))continue;
 if(r.path.startsWith("inputs/local_verified/queue2/")){omitted.push(clone(r));continue;}
 files.set(r.path,{...clone(r),operation:"ADD_NEW_FIXED_QUEUE4_ROOT_FILE"});
}
const oldHistory={};
for(const [role,key,file]of [["config","old_config","CONFIG.json"],["adapter","old_runner","ADAPTER.py"],["guard","old_guard","GUARD.json"],["selection","old_selection","SELECTION.json"],["provider_plan","old_provider_plan","PROVIDER_PLAN.json"],["outcome_map","queue3_outcome","OUTCOME_MAP.json"]])oldHistory[role]=add("inputs/history/queue3/"+file,I[key].pin,"ORIGINAL_QUEUE3_"+role.toUpperCase());
const completionPin=outcome.original_completion,resultPin=outcome.completion.result;
oldHistory.completion=add("inputs/history/queue3/QUEUE_COMPLETION.json",completionPin,"ORIGINAL_QUEUE3_COMPLETION");
oldHistory.result=add("inputs/history/queue3/QUEUE_RESULT.json",resultPin,"ORIGINAL_QUEUE3_COMPLETE_RESULT");
const prior3={status:"ORIGINAL_PARTIAL_QUEUE3_ALL_FIVE_CONSUMED_BOUND",run_id:53039924746,job_id:164236622218,head:"510bdb0092e7387f27442ab60dd7b4fe305544af",
 source_order:outcome.completion.source_order,adapter:I.old_runner.pin,config:I.old_config.pin,guard:oldHistory.guard,result:oldHistory.result,completion:oldHistory.completion,outcome_map:oldHistory.outcome_map,entries:[]};
need(eq(prior3.source_order,oldS.targets.map(t=>t.source.git_blob))&&outcome.completion.native_processes===17&&outcome.completion.final_shared_integrity_errors.length===0,"exact actual queue3");
for(let i=0;i<prior3.source_order.length;i++){
 const source=prior3.source_order[i],t=oldS.targets[i],records=outcome.diagnostics;
 const consumption=records.find(r=>r.path.endsWith("/local_first_entry_consumption/"+source+".json")),completion=records.find(r=>r.path.endsWith("/evidence/"+source+"/COMPLETION.json"));
 need(consumption?.complete&&completion?.complete,"whole original receipt");
 const ce=doc(I.receipts[consumption.original.git_blob]),co=doc(I.receipts[completion.original.git_blob]);
 need(ce.source===source&&co.source===source&&ce.module===t.module&&co.module===t.module,"actual queue3 source identity");
 need(co.accepted===(i!==2)&&co.actual_stages===(i===2?1:4),"actual queue3 partial outcome");
 const base="inputs/history/queue3/"+source+"/";
 prior3.entries.push({source,module:t.module,accepted:co.accepted,actual_stages:co.actual_stages,
  consumption:add(base+"SOURCE_CONSUMPTION.json",consumption.original,"ORIGINAL_QUEUE3_SOURCE_CONSUMPTION"),
  completion:add(base+"COMPLETION.json",completion.original,"ORIGINAL_QUEUE3_SOURCE_COMPLETION")});
}
const local=clone(I.local_descriptors);
for(const [m,d]of Object.entries(local))for(const [role,f]of Object.entries(d.files))add(f.path,f.pin,"ORIGINAL_QUALIFIED_SINGLETON_"+role.toUpperCase());
for(const r of files.values())if(r.path.startsWith("inputs/local_verified/6f47/")||r.path.startsWith("inputs/local_verified/45bbb6/"))r.role="QUALIFIED_NATIVE_PROVIDER_AND_UNCHANGED_DONOR8_FIXTURE";
const localRows=Object.values(local).map(d=>({module:d.module,source:d.source,object:d.object,status:"ORIGINAL_FOUR_GATE_ACCEPTED_RAW_COPY_VERIFIED",
 evidence:Object.fromEntries([["report","report"],["consumption","source_consumption"],["completion","completion"],["ready","ready"],["publication_manifest","publication_manifest"]].map(([k,r])=>[k,d.files[r].pin]))}));
const missing=I.queue3_result?[]:["Original complete queue3 result remains pending copy-only publication; exact pin is known and partial diagnostic is not substituted."];
if(I.queue3_result)need(eq(I.queue3_result.pin,resultPin),"whole original queue3 result identity");
const S={...clone(oldS),status:"DISABLED_PENDING_DISTINCT_QUEUE4_REVIEW",execution_authorized:false,targets,initial_provider_count:89,initial_original_provider_count:83,
 initial_local_sources:localRows.map(r=>r.source.git_blob),initial_local_providers:localRows,trace_scope:"QUALIFIED_COPY_ONLY_PROVIDER_REQUIRED_BY_SELECTED_CAPS",
 missing_inputs:missing,queued_source_dag:targets.map(t=>({source:t.source.git_blob,module:t.module,dependencies:t.queue_dependencies})),
 qualification:"Five exact unentered cap sources; one internal first-G47 to last-G47 edge. Six already-qualified original singleton objects are copied. No queue3 accepted or failed source is replayed."};
const Sa=artifact(S);
const basis={...clone(oldC.provider_basis),schema:"p196.fixed-five-exact89-copy-only-provider-basis.v1",providers:Object.fromEntries(Object.entries(providers).map(([m,r])=>[m,{source:r.source,object:r.object}]))};
const G={...clone(oldG),status:"DISABLED_PENDING_DISTINCT_FIXED_FIVE4_REVIEW",execution_authorized:false,provider_basis:basis,targets:targets.map(t=>({source:t.source.git_blob,module:t.module})),
 consumed_source_ids:[...new Set([...oldG.consumed_source_ids,...prior3.source_order])].sort(),root_reserved_sources:[...oldG.root_reserved_sources,...sources],
 post_basis_entries:[...clone(oldG.post_basis_entries),...prior3.entries.map(e=>({...e.consumption,source:e.source,module:e.module,role:"ORIGINAL_QUEUE3_SOURCE_CONSUMPTION"}))],
 queue_allocation:{owner:"Root972",sources,context},preceding_fixed_queue3:prior3,
 required_previous_queue3_outcome:{status:"ACTUAL_PARTIAL_QUEUE3_ALL_FIVE_CONSUMED_BOUND",result:resultPin,completion:completionPin,accepted_sources:outcome.completion.accepted,failed_consumed_source:prior3.source_order[2],complete_result_available:!!I.queue3_result},
 qualification:"Bounded878 consumed plus44 conservative external reservations. All five actual queue3 sources remain consumed, including failed41c G47 history. Five new cap sources remain disabled. No current queue3 result is used as a provider. Later external cohorts remain unmerged."};
G.consumed_count=G.consumed_source_ids.length;
need(G.consumed_count===878&&G.post_basis_entries.length===23&&new Set(G.root_reserved_sources).size===G.root_reserved_sources.length,"exact consumed and reserved ownership");
const Ga=artifact(G);
const C={...clone(oldC),status:"DISABLED_PENDING_DISTINCT_QUEUE4_REVIEW",execution_authorized:false,control_root:root,context,adapter_pin:I.runner.pin,
 controls:{policy:{path:"controls/queue_policy.py",pin:I.policy.pin},authority:{path:"controls/queue_authority.py",pin:I.authority.pin},finalizer:oldC.controls.finalizer},
 selection:{path:"inputs/QUEUE_SELECTION.json",pin:Sa.pin},provider_plan:{path:"inputs/PROVIDER_PLAN.json",pin:Pa.pin},base_root_reserved_sources:clone(oldG.root_reserved_sources),
 provider_basis:basis,local_verified_providers:local,preceding_fixed_queue3:prior3,fresh_authority:{...clone(oldC.fresh_authority),pin:Ga.pin},
 qualification:"Disabled fourth fixed-five cap queue. Original stage/checker/LocalRun/finalizer and14+8 preflights stay literal. Native providers are83 originals plus6f,High45,24c,Trace,clock9187,Actual1902. One actual queue dependency is enforced. Original donor8 fixture bytes are also qualified required providers, not additional context modules."};
for(const t of targets)for(const f of Object.values(t.files))add(f.path,f.pin,"EXACT_SELECTED_CAP_INPUT");
for(const [path,pin]of [["controls/queue_runner.py",I.runner.pin],["controls/queue_policy.py",I.policy.pin],["controls/queue_authority.py",I.authority.pin],["controls/queue_finalizer.py",I.finalizer.pin],["inputs/QUEUE_SELECTION.json",Sa.pin],["inputs/PROVIDER_PLAN.json",Pa.pin],["inputs/authority_rebind/FIXED_QUEUE_AUTHORITY.json",Ga.pin]])add(path,pin,"EXACT_QUEUE4_CONTROL");
C.immutable_inputs=[...files.values()].map(r=>({path:r.path,pin:r.pin}));
const Ca=artifact(C);add("CONFIG.local.json",Ca.pin,"EXACT_QUEUE4_CONFIG");
const M={...clone(oldM),status:"DISABLED_EXACT_QUEUE4_INPUTS_BOUND",control_root:root,context,files:[...files.values()],source_order:sources,
 original_queue_inputs:{config:I.old_config.pin,guard:I.old_guard.pin,selection:I.old_selection.pin,input_map:I.old_map.pin,provider_plan:I.old_provider_plan.pin},
 file_count:files.size,local_provider_count:6,initial_provider_count:89,initial_context_file_count:193,trace_scope:S.trace_scope,
 pending_files:I.queue3_result?[]:[{path:oldHistory.result.path,pin:resultPin,reason:missing[0]}],
 test_only_fixture_sources:[],donor8_fixture_scope:{paths:36,sources:["6f47e9ca23a8d82a120f1a34b7ededd04edccbae","45bbb686f3042dd478cb3ef29b0efcb5d5bd2b0e"],status:"LITERAL_DONOR8_FIXTURES_ALSO_REQUIRED_QUALIFIED_NATIVE_PROVIDERS",additional_native_nodes:0},
 removed_unused_queue2_provider_inputs:omitted,source_closure:I.source_closure.pin};
need(files.size<=320,"existing staged-input bound suffices");
const overlaysArtifact=artifact({schema:"p196.queue4.native-literal-authority-overlays.v1",source_closure:I.source_closure.pin,native_provider_plan:Pa.pin,overlays,source_object_api_changes:0,
 omitted_unused_queue2_provider_inputs:omitted,qualification:"Historical mathematical plans remain immutable. Runtime rows are the already-used complete original native dependency rows; the unchanged singleton validator checks every original dependency row literally."});
return{provider_plan:Pa,selection:Sa,guard:Ga,config:Ca,input_map:artifact(M),overlays:overlaysArtifact,specs:I.specs,
 objects:{provider_plan:P,selection:S,guard:G,config:C,input_map:M},statistics:{providers:89,originals:83,local_providers:6,nodes:94,edges:164,targets:5,internal_target_edges:1,initial_context_files:193,files:files.size,consumed:878,external_reserved:44,pending_publication_files:missing.length}};
};