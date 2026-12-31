return function build(I,H){
const clone=x=>JSON.parse(JSON.stringify(x)),doc=x=>JSON.parse(x.body),artifact=x=>{const body=JSON.stringify(x,null,2)+"\n";return{body,pin:H.pin(body)}};
const need=(ok,m)=>{if(!ok)throw Error(m)},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const oldS=doc(I.OldSelection),oldP=doc(I.OldProviderPlan),oldC=doc(I.OldConfig),oldG=doc(I.OldGuard),oldM=doc(I.OldMap);
const manifest=doc(I.Manifest),roles=Object.fromEntries(manifest.selected.map(r=>[r.role,r]));
const core={root:"/workspace/scratch/5c8c105226cc/fixed_five_native_queue3_v1",context:"/workspace/scratch/5c8c105226cc/local_firstentry_646137_v2/contexts/fixed_five3_v1"};
const specArtifacts={},targets=[],planTargets=[],formats=["SELECTED_FAILURES_PACKET","SELECTED_PIN_REPORT","TOP_LEVEL_PINS_FAILED_PACKET","SELECTED_GIT_IDS_FAILED_PACKET","TOP_LEVEL_PINS_FAILURES_PACKET"];
const commands=body=>body.split("\n").map(x=>x.trim()).filter(x=>/^#(?:check|print axioms) /.test(x));
const imports=body=>body.split("\n").filter(x=>/^import /.test(x)).flatMap(x=>x.slice(7).trim().split(/\s+/));
for(let i=0;i<I.targets.length;i++){
 const x=I.targets[i],p=doc(x.plan),peer=doc(x.peer);need(p.targets.length===1,"one source target");
 const t=p.targets[0],module=t.module,stem=module.split(".").pop();planTargets.push(clone(t));
 need(eq(t.source,x.source.pin)&&eq(t.audit,x.full.pin)&&eq(t.imported_audit,x.imported.pin),"target source tuple");
 const spec={module,enabled:false,activation_authority:"ONLY_EXACT_ROOT_FIXED_FIVE_QUEUE3",source_status:"SOURCE_ONLY_UNCOMPILED",
 object_relative_path:module.replaceAll(".","/")+".olean",public_theorem_declarations:t.full_theorem_count,
 predicate_declarations:t.predicate_bodies,literal_declarations:t.full_literal_declarations,required_leaf_stage_count:4,
 required_leaf_stage_order:["compile","default_replay","imported_axiom_audit","full_literal_audit"],
 source_plan_git_sha1:x.plan.pin.git_blob,source_review_packet:x.peer.pin.git_blob,source_review_status:peer.status};
 for(const [role,key,path] of [["source","source",module.replaceAll(".","/")+".lean"],["imported_axiom","imported","audits/"+stem+"ImportedAxioms.lean"],["audit","full","audits/"+stem+"FullAudit.lean"]]){
  const a=x[key],cmd=commands(a.body),queries=cmd.map(c=>{const kind=c.startsWith("#check ")?"check":"axioms";const n=c.slice(kind==="check"?7:14).trim();const hits=t.query_names.filter(q=>q===n||q.endsWith("."+n));need(hits.length===1,"unique query "+n);return[kind,hits[0]]});
  spec[role+"_path"]=path;spec[role+"_relative_path"]=path;spec[role+"_pin"]=[a.pin.bytes,a.pin.sha256];spec[role+"_git_sha1"]=a.pin.git_blob;
  spec[role+"_commands"]=cmd;spec[role+"_queries"]=queries;spec[role+"_imports"]=imports(a.body);
 }
 spec.ordered_native_events=[spec.source_queries.length,0,spec.imported_axiom_queries.length,spec.audit_queries.length];
 need(eq(spec.ordered_native_events,i<2?[1,0,2,1]:[3,0,6,3]),"exact query contract");
 const sa=artifact(spec),prefix="inputs/targets/"+String(i+1).padStart(2,"0")+"_"+x.source.pin.git_blob.slice(0,8)+"/";
 specArtifacts[x.name]=sa;
 const files={};
 for(const [role,key,file] of [["source","source","SOURCE.lean.txt"],["imported_axiom","imported","IMPORTED.lean.txt"],["audit","full","FULL.lean.txt"],["plan","plan","ORIGINAL_PLAN.json"],["peer","peer","SOURCE_PEER.json"]])files[role]={path:prefix+file,pin:x[key].pin};
 files.spec={path:prefix+"TARGET.json",pin:sa.pin};
 targets.push({module,source:x.source.pin,full:x.full.pin,imported:x.imported.pin,source_plan:x.plan.pin,source_peer:x.peer.pin,
 source_peer_status:peer.status,source_peer_schema:peer.schema,source_peer_format:formats[i],events:spec.ordered_native_events,queue_dependencies:[],files,spec});
}
const rows=I.qualified.map(doc),providers={...oldP.providers};for(const r of rows){need(!providers[r.module],"new provider");providers[r.module]=r;}
const graph={};for(const [m,r] of Object.entries(providers))graph[m]=clone(r.imports??oldP.graph[m]);
for(const t of planTargets)graph[t.module]=clone(t.imports);
const standards=new Set(oldP.standard_roots??["Lean","Std"]);const seen=new Set(),active=new Set(),topo=[];
function visit(m){if(standards.has(m))return;need(graph[m],"missing graph "+m);if(seen.has(m))return;need(!active.has(m),"cycle");active.add(m);for(const d of graph[m])visit(d);active.delete(m);seen.add(m);topo.push(m);}
for(const t of targets)visit(t.module);
const edges=Object.values(graph).flat().filter(m=>graph[m]).length;
need(Object.keys(providers).length===88&&Object.keys(graph).length===93&&seen.size===93&&edges===162,"minimal exact union");
const localOverlays=[];for(const x of I.targets){const p=doc(x.plan);for(const [m,r] of Object.entries(p.providers)){if(!eq(r,providers[m])){need(["P196.Direct196Overflow.ActualPrefixFromTwo","P196.Direct196Overflow.EighthBoundaryLift"].includes(m),"literal provider "+m);const a=clone(r),b=clone(providers[m]);delete a.status;delete a.authority;delete b.status;delete b.authority;need(eq(a,b),"local provider bytes or API differ");localOverlays.push({plan:x.plan.pin,module:m,original:r,selected:providers[m],difference:"ONLY_ORIGINAL_STATUS_AND_AUTHORITY_JOIN"});}}for(const [m,r] of Object.entries(p.pending_providers??{})){need(providers[m]&&eq(r.source,providers[m].source),"exact pending promotion "+m);}}
const P={...clone(oldP),status:"DISABLED_EXACT88_PROVIDER_CUSTODY_BOUND",providers,pending_providers:{},targets:planTargets,graph,topological_order:topo,
 provider_count:88,original_provider_count:83,local_four_gate_provider_count:5,pending_provider_count:0,target_count:5,node_count:93,reachable_node_count:93,project_import_edges:162,
 internal_target_edges:0,parents:I.targets.map(t=>t.plan.pin),metadata_overlays:{prior85:I.OldProviderPlan.pin,queued_qualified_rows:I.qualified.map(x=>x.pin),custody:I.RootAdoption.pin,publication:I.Manifest.pin,original_pending_rows:I.targets.map(x=>({plan:x.plan.pin,pending:doc(x.plan).pending_providers})),existing_local_authority_overlays:localOverlays},
 source_statuses:targets.map(t=>({module:t.module,source:t.source.git_blob,status:"UNENTERED_SOURCE_ONLY"})),omitted_prior_sources:oldS.targets.map(t=>t.source.git_blob)};
const Pa=artifact(P);
const files=new Map();function add(path,pin,role){const row={path,pin,role,mode:420,operation:"ADD_NEW_FIXED_QUEUE3_ROOT_FILE"};const old=files.get(path);need(!old||eq(old.pin,pin),"file conflict "+path);if(!old)files.set(path,row);return{path,pin};}
const controls=new Set(["CONFIG.local.json","controls/queue_runner.py","controls/queue_policy.py","controls/queue_authority.py","controls/queue_finalizer.py","inputs/QUEUE_SELECTION.json","inputs/PROVIDER_PLAN.json","inputs/authority_rebind/FIXED_QUEUE_AUTHORITY.json"]);
for(const r of oldM.files)if(!controls.has(r.path)&&!r.path.startsWith("inputs/targets/"))files.set(r.path,{...clone(r),operation:"ADD_NEW_FIXED_QUEUE3_ROOT_FILE"});
const common={};
for(const [role,key,file] of [["config","OldConfig","CONFIG.json"],["adapter","OldRunner","ADAPTER.py"],["guard","OldGuard","GUARD.json"],["selection","OldSelection","SELECTION.json"],["provider_plan","OldProviderPlan","PROVIDER_PLAN.json"],["publication_manifest","Manifest","PUBLICATION_MANIFEST.json"],["custody_adoption","RootAdoption","CUSTODY_ADOPTION.json"]])common[role]=add("inputs/history/queue2/"+file,I[key].pin,"ORIGINAL_QUEUE2_"+role.toUpperCase());
for(const role of ["queue_result","queue_completion","queue_ready","queue_started"])common[role]=add("inputs/history/queue2/"+role.toUpperCase()+".json",roles[role].original,"ORIGINAL_QUEUE2_"+role.toUpperCase());
const outcome=add("inputs/history/queue2/OUTCOME_MAP.json",I.OutcomeMap.pin,"ORIGINAL_QUEUE2_OUTCOME_MAP");
const prior2={status:"ORIGINAL_PARTIAL_QUEUE2_ALL_FIVE_CONSUMED_BOUND",run_id:53031160724,job_id:164207650509,head:"709277b64a236cb1afaa3218ac0d0348b9a23942",
 source_order:oldS.targets.map(t=>t.source.git_blob),adapter:I.OldRunner.pin,config:I.OldConfig.pin,guard:common.guard,result:common.queue_result,completion:common.queue_completion,outcome_map:outcome,entries:[]};
for(let i=0;i<oldS.targets.length;i++){const t=oldS.targets[i],s=t.source.git_blob,base="inputs/history/queue2/"+s+"/";const consumption=add(base+"SOURCE_CONSUMPTION.json",roles[s+"/source_consumption"].original,"ORIGINAL_QUEUE2_SOURCE_CONSUMPTION");const completion=add(base+"COMPLETION.json",roles[s+"/completion"].original,"ORIGINAL_QUEUE2_COMPLETION");prior2.entries.push({source:s,module:t.module,accepted:i!==2,actual_stages:i===2?1:4,consumption,completion});}
const local=clone(oldC.local_verified_providers);
for(let i=0;i<rows.length;i++){
 const r=rows[i],t=oldS.targets.find(t=>t.module===r.module),s=r.source.git_blob,base="inputs/local_verified/queue2/"+s.slice(0,8)+"/",f={};
 for(const [role,oldRole,file] of [["source","source","SOURCE.lean.txt"],["audit","audit","FULL.lean.txt"],["imported_axiom","imported_axiom","IMPORTED.lean.txt"],["plan","plan","ORIGINAL_PLAN.json"],["target","spec","TARGET.json"]])f[role]=add(base+file,t.files[oldRole].pin,"ORIGINAL_QUEUE2_PROVIDER_"+role);
 for(const role of ["report","ready","promotion","accepted_object","stage_compile","stage_default_replay","stage_imported_axiom_audit","stage_full_literal_audit"]){const ext=role==="accepted_object"?".olean":role.startsWith("stage_")?".log":".json";f[role]=add(base+role.toUpperCase()+ext,roles[s+"/"+role].original,"ORIGINAL_QUEUE2_PROVIDER_"+role);}
 const e=prior2.entries.find(e=>e.source===s);f.source_consumption=e.consumption;f.completion=e.completion;
 for(const [role,a] of Object.entries(common))f[role]=a;
 f.qualified_row=add(base+"QUALIFIED_PROVIDER_ROW.json",I.qualified[i].pin,"LITERAL_ROOT_QUALIFIED_PROVIDER");
 need(Object.keys(f).length===27,"exact27 evidence roles");
 local[r.module]={schema:"p196.original-queued-four-gate-copied-provider.v1",status:"LOCAL_FOUR_GATE_VERIFIED_COPY_ONLY",module:r.module,source:r.source,object:r.object,query_events:t.events,
 original_run:{run_id:53031160724,job_id:164207650509,head:"709277b64a236cb1afaa3218ac0d0348b9a23942"},
 publication_run:{run_id:53035308135,job_id:164221378501,head:"e139bdbd63f12a4aad6b1b20053c6163d9302cf3"},
 provider_execution_permitted:false,canonical_registry_promotion:false,files:f};
}
const S={...clone(oldS),status:"DISABLED_PENDING_DISTINCT_QUEUE3_REVIEW",execution_authorized:false,targets,initial_provider_count:88,
 initial_local_sources:[...oldS.initial_local_sources,...rows.map(r=>r.source.git_blob)],initial_local_providers:[...oldS.initial_local_providers,...rows.map(r=>({module:r.module,source:r.source,object:r.object,status:"ORIGINAL_FOUR_GATE_ACCEPTED_RAW_COPY_VERIFIED",evidence:{report:r.authority.native_report,consumption:r.authority.source_consumption,completion:r.authority.completion,ready:local[r.module].files.ready.pin,publication_manifest:r.authority.publication_manifest}}))],queued_source_dag:targets.map(t=>({source:t.source.git_blob,module:t.module,dependencies:[]}))};
const Sa=artifact(S);
const basis=clone(oldC.provider_basis);basis.schema="p196.fixed-five-exact88-copy-only-provider-basis.v1";
for(const r of rows)basis.providers[r.module]={source:r.source,object:r.object};
const G={...clone(oldG),status:"DISABLED_PENDING_DISTINCT_FIXED_FIVE3_REVIEW",execution_authorized:false,provider_basis:basis,targets:targets.map(t=>({source:t.source.git_blob,module:t.module})),
 consumed_source_ids:[...new Set([...oldG.consumed_source_ids,...prior2.source_order])].sort(),root_reserved_sources:[...oldG.root_reserved_sources,...targets.map(t=>t.source.git_blob)],
 post_basis_entries:[...oldG.post_basis_entries,...prior2.entries.map(e=>({...e.consumption,source:e.source,module:e.module,role:"ORIGINAL_QUEUE2_SOURCE_CONSUMPTION"}))],
 queue_allocation:{owner:"Root972",sources:targets.map(t=>t.source.git_blob),context:core.context},preceding_fixed_queue2:prior2,
 required_previous_queue2_outcome:{status:"ACTUAL_PARTIAL_QUEUE2_ALL_FIVE_CONSUMED_BOUND",result:common.queue_result.pin,completion:common.queue_completion.pin,accepted_sources:prior2.entries.filter(e=>e.accepted).map(e=>e.source),failed_consumed_source:prior2.source_order[2]},
 qualification:"Bounded873 consumed plus44 conservative external reservations. All five queue2 sources remain consumed, including failed actual5. Five new exact independent targets remain disabled pending distinct review and Root activation. Later external cohorts remain unmerged."};
G.consumed_count=G.consumed_source_ids.length;need(G.consumed_count===873&&G.post_basis_entries.length===18,"known consumption");
const Ga=artifact(G);
const C={...clone(oldC),status:"DISABLED_PENDING_DISTINCT_QUEUE3_REVIEW",execution_authorized:false,control_root:core.root,context:core.context,adapter_pin:I.Runner.pin,
 controls:{policy:{path:"controls/queue_policy.py",pin:I.Policy.pin},authority:{path:"controls/queue_authority.py",pin:I.Authority.pin},finalizer:oldC.controls.finalizer},
 selection:{path:"inputs/QUEUE_SELECTION.json",pin:Sa.pin},provider_plan:{path:"inputs/PROVIDER_PLAN.json",pin:Pa.pin},base_root_reserved_sources:clone(oldG.root_reserved_sources),
 provider_basis:basis,local_verified_providers:local,preceding_fixed_queue2:prior2,
 fresh_authority:{...clone(oldC.fresh_authority),pin:Ga.pin},
 qualification:"Disabled independent fixed-five queue3. Original stage/checker/LocalRun/finalizer and14+8 pure checks stay literal. Native providers are83original plus clock9187,24c and three original queue2 accepted objects. Original failed actual5 remains consumed. Test-only donor objects remain outside the native context. No source/provider replay."};
for(const t of targets)for(const r of Object.values(t.files))add(r.path,r.pin,"EXACT_SELECTED_SOURCE_INPUT");
for(const [path,pin] of [["controls/queue_runner.py",I.Runner.pin],["controls/queue_policy.py",I.Policy.pin],["controls/queue_authority.py",I.Authority.pin],["controls/queue_finalizer.py",I.Finalizer.pin],["inputs/QUEUE_SELECTION.json",Sa.pin],["inputs/PROVIDER_PLAN.json",Pa.pin],["inputs/authority_rebind/FIXED_QUEUE_AUTHORITY.json",Ga.pin]])add(path,pin,"EXACT_QUEUE3_CONTROL");
C.immutable_inputs=[...files.values()].map(r=>({path:r.path,pin:r.pin}));
const Ca=artifact(C);add("CONFIG.local.json",Ca.pin,"EXACT_QUEUE3_CONFIG");
const M={...clone(oldM),status:"DISABLED_EXACT_QUEUE3_INPUTS_BOUND",control_root:core.root,context:core.context,files:[...files.values()],source_order:targets.map(t=>t.source.git_blob),
 original_queue_inputs:{config:I.OldConfig.pin,guard:I.OldGuard.pin,selection:I.OldSelection.pin,input_map:I.OldMap.pin,provider_plan:I.OldProviderPlan.pin},file_count:files.size,local_provider_count:5,
 initial_provider_count:88,initial_context_file_count:191};
return{provider_plan:Pa,selection:Sa,guard:Ga,config:Ca,input_map:artifact(M),specs:specArtifacts,objects:{provider_plan:P,selection:S,guard:G,config:C,input_map:M},
 statistics:{providers:88,originals:83,local_providers:5,nodes:93,edges:162,targets:5,internal_target_edges:0,initial_context_files:191,files:files.size,consumed:873,external_reserved:G.reserved_source_ids.length}};
};