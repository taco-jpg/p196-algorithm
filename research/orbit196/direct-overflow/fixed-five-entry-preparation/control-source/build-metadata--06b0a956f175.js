
const copy=x=>JSON.parse(JSON.stringify(x));
const json=x=>JSON.stringify(x,null,2)+"\n";
const wrap=x=>({body:json(x),pin:H.pin(json(x))});
const root="/workspace/scratch/5c8c105226cc/fixed_five_native_queue_v1";
const context="/workspace/scratch/5c8c105226cc/local_firstentry_646137_v2/contexts/fixed_five_v1";
const known=I.donor_config,oldGuard=I.donor_guard,targets=I.targets,sources=targets.map(x=>x.row.source.git_blob);
const local=copy(I.local_providers),d1902=local["P196.Direct196Overflow.BActualFourEighteenFiveHighBlock"];
const rawReady=d1902.status==="LOCAL_FOUR_GATE_VERIFIED_COPY_ONLY";
const missing=rawReady?[]:["Actual1902 complete report/READY/object/publication manifest custody"];
const providers=copy(I.donor_provider_plan.providers);
const original24=copy(I.original_24_provider);
function acceptedRow(old,d){
 return {...copy(old),status:d.status==="LOCAL_FOUR_GATE_VERIFIED_COPY_ONLY"?"LOCAL_FOUR_GATE_VERIFIED":"LOCAL_FOUR_GATE_ACCEPTED_RAW_CUSTODY_PENDING",
  object:copy(d.object),authority:{schema:"p196.exact-local-native-four-gate-authority.v1",
   status:d.status==="LOCAL_FOUR_GATE_VERIFIED_COPY_ONLY"?"LOCAL_FOUR_GATE_VERIFIED":"ACTUAL_FOUR_GATE_ACCEPTED_RAW_CUSTODY_PENDING",
   run:d.original_run,original_artifact:d.original_artifact,report:d.files.report.pin,
   completion:d.files.completion.pin,source_consumption:d.files.source_consumption.pin,
   original_ready:d.files.ready.pin,source_plan:d.files.plan.pin,source:d.source,object:d.object,
   full:d.files.audit.pin,imported:d.files.imported_axiom.pin,
   stage_logs:Object.fromEntries(["compile","default_replay","imported_axiom_audit","full_literal_audit"].map(k=>[k,d.files["stage_"+k].pin])),
   publication_manifest:d.files.publication_manifest.pin,publication_run:d.publication_run,
   canonical_registry_admission:false,provider_recompilation:false,
   custody_qualification:d.status==="LOCAL_FOUR_GATE_VERIFIED_COPY_ONLY"?"Exact original four-gate result and copy-only published bytes; no replay.":"Actual acceptance is established; raw custody remains a blocking input."}};
}
const d24=local["P196.Direct196Overflow.EighthBoundaryLift"];
providers[d24.module]=acceptedRow(original24,d24);
providers[d1902.module]=acceptedRow(I.donor_provider_plan.targets[0],d1902);
const graph={};
for(const r of [...Object.values(providers),...targets.map(x=>x.row)])graph[r.module]=r.imports.filter(m=>m.startsWith("P196."));
const order=[],active=new Set(),done=new Set();
function visit(m){if(done.has(m))return;if(active.has(m)||!graph[m])throw Error("Invalid graph "+m);active.add(m);graph[m].forEach(visit);active.delete(m);done.add(m);order.push(m);}
Object.keys(graph).forEach(visit);
const projectEdges=Object.values(graph).reduce((n,a)=>n+a.length,0);
if(Object.keys(providers).length!==87||order.length!==92||projectEdges!==158)throw Error("Queue closure cardinality");
const providerPlan={schema:"p196.fixed-five-current-provider-union.v1",
 status:rawReady?"DISABLED_EXACT87_PROVIDER_CUSTODY_BOUND":"DISABLED_ONE_RAW_CUSTODY_JOIN_PENDING",
 providers,pending_providers:{},targets:targets.map(x=>copy(x.row)),graph,topological_order:order,standard_roots:["Lean","Std"],
 provider_count:87,original_provider_count:83,local_four_gate_provider_count:4,pending_provider_count:rawReady?0:1,
 target_count:5,node_count:92,project_import_edges:158,
 source_statuses:"All five targets remain source-only. Local providers retain original four-gate authority without canonical promotion.",
 original_provider_plan:I.original_provider_plan.pin,
 parents:{actual1902_original_plan:I.donor_provider_plan_pin,exact_five_tuple:I.tuple.pin,source_plans:targets.map(x=>x.plan.pin)},
 metadata_overlays:{original_24_provider:original24,selected_24_provider:providers[d24.module],
  actual1902_original_target:copy(I.donor_provider_plan.targets[0]),selected_actual1902_provider:providers[d1902.module],
  qualification:"Explicit original-result authority overlays. All83 original rows and the selected6f/High rows remain JSON-literal."},
 trace_scope:"CONSUMPTION_ONLY_NOT_A_PROVIDER",missing_inputs:missing,native_actions:0,provider_replays:0,object_acquisitions_by_author:0,inverse_evaluations:0};
const planW=wrap(providerPlan);
const limits={per_stage_wall_seconds:600,per_stage_cpu_seconds:600,per_stage_memory_bytes:8589934592,cpu_count:1,
 per_source_seconds:750,per_source_final_reserve_seconds:30,queue_seconds:3900,queue_final_reserve_seconds:150,
 max_native_processes:20,provider_builds:0,provider_replays:0,automatic_source_retry:false};
const localOrder=["P196.Direct196Overflow.BSavedSevenPathEighthObstructions","P196.Direct196Overflow.BHighCarryShortBlock",
 "P196.Direct196Overflow.EighthBoundaryLift","P196.Direct196Overflow.BActualFourEighteenFiveHighBlock"];


const selection={schema:"p196.root972.fixed-five-source-queue.v1",status:"DISABLED_PENDING_DISTINCT_QUEUE_REVIEW",
 execution_authorized:false,owner:"Root972",targets:targets.map((x,i)=>{
 const path="inputs/targets/"+String(i+1).padStart(2,"0")+"_"+x.row.source.git_blob.slice(0,8);
 const fs={source:{path:path+"/SOURCE.lean.txt",pin:x.source.pin},imported_axiom:{path:path+"/IMPORTED.lean.txt",pin:x.imported.pin},
 audit:{path:path+"/FULL.lean.txt",pin:x.full.pin},plan:{path:path+"/ORIGINAL_PLAN.json",pin:x.plan.pin},
 peer:{path:path+"/SOURCE_PEER.json",pin:x.peer.pin},spec:{path:path+"/TARGET.json",pin:x.spec.pin}};
 return {module:x.row.module,source:x.source.pin,full:x.full.pin,imported:x.imported.pin,source_plan:x.plan.pin,source_peer:x.peer.pin,
 source_peer_status:JSON.parse(x.peer.body).status,events:JSON.parse(x.spec.body).ordered_native_events,
 queue_dependencies:i===4?[sources[2],sources[3]]:[],files:fs,spec:JSON.parse(x.spec.body)};}),
 initial_original_provider_count:83,initial_provider_count:87,initial_local_sources:localOrder.map(m=>local[m].source.git_blob),
 initial_local_providers:localOrder.map(m=>{const d=local[m];return {module:m,source:d.source,object:d.object,
 status:d.status==="LOCAL_FOUR_GATE_VERIFIED_COPY_ONLY"?"ORIGINAL_FOUR_GATE_ACCEPTED_RAW_COPY_VERIFIED":d.status,
 evidence:{report:d.files.report.pin,consumption:d.files.source_consumption.pin,completion:d.files.completion.pin,
 ready:d.files.ready.pin,publication_manifest:d.files.publication_manifest.pin}};}),
 limits,trace_scope:"CONSUMPTION_ONLY_NOT_A_PROVIDER",missing_inputs:missing,
 failure_policy:"Ordinary failed leaves are preserved. Independent leaves continue only after shared integrity passes. Failed or skipped dependencies cause no-entry skips. No source or queue retry.",
 queued_source_dag:targets.map((x,i)=>({source:sources[i],module:x.row.module,dependencies:i===4?[sources[2],sources[3]]:[]})),native_actions:0};
const selectionW=wrap(selection);
const basis={schema:"p196.fixed-five-exact87-copy-only-provider-basis.v1",ready:known.provider_basis.ready,runtime_records:1497,
 providers:Object.fromEntries(Object.entries(providers).map(([m,r])=>[m,{source:r.source,object:r.object}]))};
const prior={source:d1902.source.git_blob,module:d1902.module,run_id:d1902.original_run.run_id,job_id:d1902.original_run.job_id,
 head:d1902.original_run.head,accepted:true,actual_stages:4,consumption:copy(d1902.files.source_consumption),completion:copy(d1902.files.completion)};
const guard=copy(oldGuard);
delete guard.target;delete guard.module;delete guard.context_allocation;
guard.schema="p196.root972.fixed-five-source-guard.v1";
guard.status="DISABLED_PENDING_DISTINCT_FIXED_QUEUE_CONTROL_REVIEW";
guard.execution_authorized=false;
guard.targets=targets.map(x=>({source:x.row.source.git_blob,module:x.row.module}));
guard.root_reserved_sources=[...oldGuard.root_reserved_sources,...sources];
if(new Set(guard.root_reserved_sources).size!==guard.root_reserved_sources.length)throw Error("Duplicate owner source");
guard.provider_basis=basis;guard.queue_allocation={owner:"Root972",sources,context};
guard.post_basis_entries.push({...copy(prior.consumption),source:prior.source,module:prior.module,role:"SOURCE_CONSUMPTION"});
guard.consumed_source_ids=[...new Set([...oldGuard.consumed_source_ids,prior.source])].sort();
guard.consumed_count=guard.consumed_source_ids.length;
if(guard.consumed_count!==864||guard.reserved_source_ids.length!==44)throw Error("Bounded actual accounting");
guard.provider_overlap_check={...guard.provider_overlap_check,local_four_gate_provider_count:4,
 status:"EXACT87 SOURCE/OBJECT DISJOINTNESS ENFORCED AT PREPARATION AND EACH LEAF STAGE"};
guard.actual_ready_binding="Copy-only shared READY and each leaf READY are created from exact verified bytes; no future receipt is fabricated.";
guard.required_previous_outcome={source:prior.source,status:rawReady?"ACTUAL_FOUR_GATE_PASS_AND_RAW_CUSTODY_BOUND":"ACTUAL_FOUR_GATE_PASS_RAW_CUSTODY_PENDING",
 source_consumption:prior.consumption.pin,completion:prior.completion.pin,publication_manifest:d1902.files.publication_manifest.pin};
guard.allocation_provenance={owner:"Root972",request:"Explicit fixed five-source queue with shared hydration and four original gates per leaf",
 status:"DISABLED_PENDING_DISTINCT_QUEUE_REVIEW",original_singleton_guard:I.donor_guard_pin};
guard.qualification="Known864 consumed plus44 conservative external reservations in the pinned Guard1-9/Root scope. Later external cohorts remain unmerged. Five queued sources are explicitly allocated to Root972 and remain unentered. Original authority and durable per-leaf entry are rechecked before native stages.";
const guardW=wrap(guard);


const fileMap=new Map();
function add(path,pin,role){if(!pin||!pin.sha256)return;
 const row={path,pin:copy(pin),role,mode:420,operation:"ADD_NEW_FIXED_QUEUE_ROOT_FILE"};
 if(fileMap.has(path)&&JSON.stringify(fileMap.get(path).pin)!==JSON.stringify(row.pin))throw Error("Path pin conflict "+path);
 fileMap.set(path,row);}
for(const row of I.donor_map.files){
 if(["CONFIG.local.json","controls/local_copied_provider.py","controls/finalize_eighty_five.py"].includes(row.path))continue;
 add(row.path,row.pin,"UNCHANGED_ORIGINAL_SINGLETON_INPUT");}
add("original/SINGLETON_ADAPTER.py",I.donor_adapter.pin,"UNCHANGED_SINGLETON_OPERATIONAL_DONOR");
add("original/FINALIZER85.py",I.original_finalizer.pin,"UNCHANGED_SINGLETON_COUNT85_FINALIZER");
add("original/SINGLETON_CONFIG.json",I.donor_config_pin,"UNCHANGED_ACTUAL1902_CONFIGURATION");
add("original/SINGLETON_INPUT_MAP.json",I.donor_map_pin,"UNCHANGED_ACTUAL1902_INPUT_MAP");
add("original/SINGLETON_PLAN.json",I.donor_hosted_plan.pin,"UNCHANGED_REPAIR1_HOSTED_DONOR_PLAN");
add("original/SINGLETON_CONTROLLER.py",I.donor_controller.pin,"UNCHANGED_REPAIR1_HOSTED_DONOR_CONTROLLER");
add("original/ORIGINAL83_SOURCE_PLAN.json",I.original_provider_plan.pin,"LITERAL_ORIGINAL83_PROVIDER_ROWS_WITH_HISTORICAL_TARGET");
for(const d of Object.values(local))for(const[role,file]of Object.entries(d.files))add(file.path,file.pin,"ORIGINAL_LOCAL_FOUR_GATE_"+role.toUpperCase());
for(const row of selection.targets)for(const[role,file]of Object.entries(row.files))add(file.path,file.pin,"EXACT_FIXED_QUEUE_"+role.toUpperCase());
for(const[k,path]of Object.entries({runner:"controls/queue_runner.py",policy:"controls/queue_policy.py",
 authority:"controls/queue_authority.py",finalizer:"controls/queue_finalizer.py"}))add(path,I.code[k].pin,"NEW_EXPLICIT_FIXED_QUEUE_"+k.toUpperCase());
add("inputs/QUEUE_SELECTION.json",selectionW.pin,"DISABLED_EXACT_FIVE_SOURCE_SELECTION");
add("inputs/PROVIDER_PLAN.json",planW.pin,"EXACT83_PLUS4_LOCAL_PROVIDER_UNION");
add("inputs/authority_rebind/FIXED_QUEUE_AUTHORITY.json",guardW.pin,"DISABLED_EXACT_FIXED_QUEUE_GUARD");
const config={schema:"p196.root972.fixed-five-native-config.v1",status:"DISABLED_PENDING_DISTINCT_FIXED_QUEUE_REVIEW",
 execution_authorized:false,owner:"Root972",control_root:root,context,consumption_root:known.consumption_root,
 automatic_source_retry:false,automatic_queue_retry:false,adapter_pin:I.code.runner.pin,
 controls:{policy:{path:"controls/queue_policy.py",pin:I.code.policy.pin},
 authority:{path:"controls/queue_authority.py",pin:I.code.authority.pin},finalizer:{path:"controls/queue_finalizer.py",pin:I.code.finalizer.pin}},
 selection:{path:"inputs/QUEUE_SELECTION.json",pin:selectionW.pin},provider_plan:{path:"inputs/PROVIDER_PLAN.json",pin:planW.pin},
 original_provider_plan:{path:"original/ORIGINAL83_SOURCE_PLAN.json",pin:I.original_provider_plan.pin},
 original_runner:copy(known.original_runner),donor_adapter:{path:"original/SINGLETON_ADAPTER.py",pin:I.donor_adapter.pin},
 historical_guard:{path:"inputs/authority_rebind/ACTUAL_HIGH_BLOCK_AUTHORITY.json",pin:I.donor_guard_pin},
 base_root_reserved_sources:copy(oldGuard.root_reserved_sources),limits:copy(known.limits),queue_limits:limits,
 toolchain:known.toolchain,checker_root:known.checker_root,basis_ready:copy(known.basis_ready),provider_basis:basis,
 fresh_authority:{path:"inputs/authority_rebind/FIXED_QUEUE_AUTHORITY.json",pin:guardW.pin},
 preceding_run:copy(known.preceding_run),preceding_run_evidence:copy(known.preceding_run_evidence),
 preceding6e41:copy(known.preceding6e41),preceding6f47:copy(known.preceding6f47),
 additional_actual_entries:[...copy(known.additional_actual_entries),prior],preceding1902:prior,local_verified_providers:local,
 immutable_inputs:[...fileMap.values()].map(r=>({path:r.path,pin:r.pin})),
 qualification:"Explicit disabled five-target DAG. Original LocalRun and stage/checker remain literal. New shared-context authority and one finalizer count expression are separately reviewed. No provider recompilation or source retry. All original receipts and failed predecessor identities remain."};
const configW=wrap(config);
add("CONFIG.local.json",configW.pin,"DISABLED_FIXED_QUEUE_CONFIGURATION");
const inputMap={schema:"p196.fixed-five-immutable-input-map.v1",status:"DISABLED_PENDING_DISTINCT_FIXED_QUEUE_REVIEW",
 control_root:root,context,files:[...fileMap.values()],pending_files:missing,source_order:sources,original_singleton_inputs:I.donor_map_pin,
 file_count:fileMap.size,local_provider_count:4,original_provider_count:83,initial_provider_count:87,initial_context_file_count:189,
 trace_scope:"CONSUMPTION_ONLY_NOT_A_PROVIDER",existing_singleton_files_modified:0,native_actions:0};
if(fileMap.size>256)throw Error("Input map exceeds fixed bound");
return {providerPlan:planW,selection:selectionW,guard:guardW,config:configW,inputMap:wrap(inputMap),
 providerRows:providers,prior1902:prior,limits,rawReady,missing,targetRows:selection.targets,topology:order};
