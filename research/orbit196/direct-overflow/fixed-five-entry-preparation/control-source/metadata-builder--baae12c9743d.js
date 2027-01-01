"use strict";
return function finishDisabledQueue5(I,H) {
  const parse=a=>JSON.parse(a.body), copy=x=>JSON.parse(JSON.stringify(x));
  const same=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
  function stable(x){if(Array.isArray(x))return x.map(stable);if(x&&typeof x==="object")
    return Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])]));
    return x;}
  function need(v,m){if(!v)throw Error(m);}
  function artifact(x){const body=JSON.stringify(x,null,2)+"\n";return {body,pin:H.pin(body)};}
  const P=parse(I.providerDraft),S=parse(I.selectionDraft),G=parse(I.guardDraft),
    C=parse(I.configDraft),M=parse(I.mapDraft),HP=parse(I.hostedDraft);
  const Q=parse(I.queueResult),A=parse(I.custody);
  const oldPending=copy(P.pending_providers),mods=Object.keys(oldPending);
  need(mods.length===3 && Object.keys(I.descriptors).length===3 &&
    Object.keys(I.rows).length===3,"Exactly three original custody overlays required");
  need(Q.native_processes===13 && Q.provider_builds===0 && Q.provider_replays===0 &&
    Q.status==="PARTIAL_OR_FAILED_QUEUE_PRESERVED" &&
    Q.final_shared_integrity_errors.length===0,"Wrong original queue4 outcome");
  for(const module of mods){
    const row=parse(I.rows[module]),d=I.descriptors[module];
    need(!P.providers[module] && same(row.source,oldPending[module].source) &&
      same(row.source,d.source) && same(row.object,d.object) &&
      row.authority.provider_replay_allowed===false &&
      same(row.authority.custody_adoption,I.custody.pin) &&
      same(row.authority.publication_manifest,I.manifest.pin),
      "Original provider identity or Root custody changed: "+module);
    for(const key of Object.keys(oldPending[module]))
      if(!["status","object"].includes(key))
        need(same(row[key],oldPending[module][key]),
          "Original public/source/import field changed: "+module+":"+key);
    P.providers[module]=row;
    C.local_verified_providers[module]=d;
    const entry=S.initial_local_providers.find(r=>r.module===module);
    need(entry && same(entry.source,row.source) && entry.object===null,
      "Unexpected selected local provider");
    entry.object=row.object;
    entry.status="ORIGINAL_FOUR_GATE_ACCEPTED_RAW_COPY_VERIFIED";
    entry.evidence={report:d.files.report.pin,consumption:d.files.source_consumption.pin,
      completion:d.files.completion.pin,ready:d.files.ready.pin,
      publication_manifest:d.files.publication_manifest.pin};
    entry.original_run=d.original_run;
    entry.provider_replay_allowed=false;
    entry.canonical_registry_promotion=false;
  }
  need(Object.keys(P.providers).length===96 && Object.keys(P.graph).length===101 &&
    Object.values(P.graph).reduce((n,a)=>n+a.length,0)===179,
    "Exact96/101/179 closure differs");
  P.pending_providers={};P.provider_count=96;P.local_four_gate_provider_count=13;
  P.pending_provider_count=0;
  P.status="COMPLETE_ORIGINAL_CUSTODY_DISABLED_NATIVE_CONTROL_REVIEW_PENDING";
  P.execution_authorized=false;P.authority_frozen=false;
  P.missing_inputs=["Distinct complete control review and Root-only freeze/activation"];
  P.expected_after_exact_custody={initial_provider_count:96,initial_context_files:207,
    status:"ORIGINAL_CUSTODY_JOIN_COMPLETE_NO_NATIVE_REPLAY"};
  P.parents.queue4_whole_original_result=I.queueResult.pin;
  P.parents.queue4_publication_manifest=I.manifest.pin;
  P.parents.queue4_original_custody=I.custody.pin;
  P.queue4_exact_custody_overlay={preserved_source_only_pending_rows:oldPending,
    qualified_rows:Object.fromEntries(mods.map(m=>[m,I.rows[m].pin])),
    custody:I.custody.pin,publication_manifest:I.manifest.pin,
    native_calls:0,provider_replays:0,canonical_registry_promotion:false};
  P.qualification="Exact96 qualified copied providers and five unentered selected sources;101 reachable nodes/179 project edges. Three original queue4 passes retain their complete original report/object custody. Failed aaa7 and old41c remain consumed historical sources; skipped16422 remains unconsumed. Source/audit/public contracts and all93 earlier provider rows remain literal. Native control remains disabled.";
  const provider=artifact(P);
  S.source_closure=provider.pin;
  S.status="DISABLED_QUEUE5_COMPLETE_ORIGINAL_CUSTODY_CONTROL_REVIEW_PENDING";
  S.execution_authorized=false;
  S.missing_inputs=["distinct_acyclic_adapter_review","Root_final_freeze_and_activation"];
  S.qualification="Five explicit unentered source identities with two real import dependencies. All thirteen required copied local providers now have exact original custody. Failed or skipped sources keep their original outcomes. Original four gates, budgets, durable consumption and no-provider-replay rules remain.";
  const selection=artifact(S);
  const basis={schema:"p196.fixed-five-exact96-copy-only-provider-basis.v1",
    ready:C.provider_basis.ready,runtime_records:1497,
    providers:Object.fromEntries(Object.entries(P.providers).map(([m,r])=>[m,{source:r.source,object:r.object}]))};
  G.provider_basis=copy(basis);
  G.status="DISABLED_QUEUE5_COMPLETE_CUSTODY_ROOT_REVIEW_PENDING";
  G.execution_authorized=false;
  G.required_previous_queue4_outcome.complete_result_available=true;
  G.queue4_custody_adoption=I.custody.pin;
  G.queue4_publication_manifest=I.manifest.pin;
  G.provider_overlap_check.status="EXACT96 SOURCE/OBJECT DISJOINTNESS REQUIRED BEFORE PREPARATION AND EACH LEAF STAGE; ORIGINAL RAW CUSTODY COMPLETE";
  G.qualification="Bounded882 actual consumed plus44 unchanged conservative external reservations. Four original queue4 sources remain consumed, including failed aaa7; skipped16422 remains unconsumed and reserved exactly once. All96 provider pairs have original qualification and custody. The five selected unentered source identities remain disabled until distinct review and Root-only freeze. No later external cohort is silently adopted.";
  const guard=artifact(G);
  C.provider_basis=copy(basis);C.selection.pin=selection.pin;
  C.provider_plan.pin=provider.pin;C.fresh_authority.pin=guard.pin;
  C.status="DISABLED_QUEUE5_COMPLETE_CUSTODY_CONTROL_REVIEW_PENDING";
  C.execution_authorized=false;
  C.qualification="Disabled fifth queue:83 literal original providers plus13 required copied local providers,96/207 initial context. FirstLive/LastHead and G42Three/KStep are the two real target dependencies. Original LocalRun/stages/checker/finalizer, all four gates and no-retry/source accounting remain. Original finite46a/d763/deferred002 objects are not selected or acquired.";
  const files=copy(M.files),additions={};
  function put(path,pin,role){
    const rows=files.filter(r=>r.path===path);need(rows.length<=1,"Duplicate input path");
    if(rows.length)rows[0].pin=pin;
    else files.push({path,pin,role,mode:420,operation:"ADD_NEW_FIXED_QUEUE5_ROOT_FILE"});
  }
  put("inputs/PROVIDER_PLAN.json",provider.pin,"EXACT_QUALIFIED_PROVIDER_CLOSURE");
  put("inputs/QUEUE_SELECTION.json",selection.pin,"EXACT_FIXED_FIVE_SELECTION");
  put("inputs/authority_rebind/FIXED_QUEUE_AUTHORITY.json",guard.pin,"EXACT_DISABLED_SOURCE_AUTHORITY");
  for(const [path,a]of Object.entries(I.custodyTextFiles)){
    need(same(H.pin(a.body),a.pin),"Changed selected original text: "+path);
    put(path,a.pin,"ORIGINAL_QUEUE4_COPIED_PROVIDER_EVIDENCE");additions[path]=a;
  }
  for(const d of Object.values(I.descriptors))
    for(const r of Object.values(d.files))
      put(r.path,r.pin,"ORIGINAL_QUEUE4_COPIED_PROVIDER_EVIDENCE");
  const resultPath=C.preceding_fixed_queue4.result.path;
  need(same(C.preceding_fixed_queue4.result.pin,I.queueResult.pin),"Original result pin changed");
  put(resultPath,I.queueResult.pin,"ORIGINAL_QUEUE4_COMPLETE_RESULT");additions[resultPath]=I.queueResult;
  C.immutable_inputs=files.filter(r=>r.path!=="CONFIG.local.json").map(r=>({path:r.path,pin:r.pin}));
  const config=artifact(C);
  put("CONFIG.local.json",config.pin,"EXACT_DISABLED_FIXED_QUEUE_CONFIG");
  need(files.length===new Set(files.map(r=>r.path)).size && files.length<=512,
    "Final input count or path uniqueness differs");
  need(files.every(r=>r.mode===420 && r.pin.bytes<=16777216),"Input mode or bound changed");
  M.files=files;M.file_count=files.length;M.pending_files=[];
  M.status="DISABLED_QUEUE5_COMPLETE_CUSTODY_AND_CONTROL_REVIEW_PENDING";
  M.source_closure=provider.pin;
  M.current_copy_status={qualified:96,pending_original_custody:0,execution_authorized:false};
  const input_map=artifact(M);
  let transport=I.transportDraft.body;
  const marker="        self.assertEqual(len(rows),402)";
  need(transport.split(marker).length===2,"Missing exact draft row-count assertion");
  transport=transport.replace(marker,"        self.assertEqual(len(rows),"+files.length+")");
  const transport_tests={body:transport,pin:H.pin(transport)};
  HP.status="DISABLED_QUEUE5_COMPLETE_CUSTODY_AND_DISTINCT_CONTROL_REVIEW_PENDING";
  HP.execution.authorized=false;
  Object.assign(HP.fresh,{status:"DISABLED_COMPLETE_CUSTODY_NINE_INPUT_REVIEW_PENDING",
    config:config.pin,guard:guard.pin,input_map:input_map.pin,
    selection:selection.pin,provider_plan:provider.pin,files,pending_files:[],
    independent_adapter_peer:null});
  HP.source_selection=selection.pin;HP.source_tuple=provider.pin;
  HP.preflight.transport_pin=transport_tests.pin;
  HP.provider_graph.currently_qualified_providers=96;
  HP.provider_graph.pending_original_custody=0;
  HP.local_provider_custody={status:"ALL_THIRTEEN_REQUIRED_LOCAL_PROVIDERS_ORIGINAL_CUSTODY_VERIFIED",
    original_singleton_count:6,qualified_queue2_count:2,qualified_queue3_count:2,
    qualified_queue4_count:3,queue4_original_pass_custody_pending_count:0,
    queue4_custody_adoption:I.custody.pin,queue4_publication_manifest:I.manifest.pin,
    qualification:"Copy only required original source/object pairs. No accepted source, checker or provider is rebuilt or replayed."};
  HP.unresolved=["Final acyclic nine-input adapter review and exact hosted control review; activation belongs only to Root"];
  HP.final_control_freeze_allowed_delta=HP.final_control_freeze_allowed_delta.map(x=>
    x.replace("all four preflight programs","all five preflight programs"));
  HP.staged_input_count_bound.exact_known_rows=files.length;
  HP.authoring_status="DISABLED_COMPLETE_ORIGINAL_CUSTODY_NO_NEW_NATIVE_OR_ARCHIVE_ACTION";
  const hosted_plan=artifact(HP);
  const controllerBody=I.controllerTemplate.body.replace(/^PLAN_PIN=None$/m,
    "PLAN_PIN="+JSON.stringify(hosted_plan.pin));
  need(controllerBody!==I.controllerTemplate.body,"Missing disabled controller template");
  const controller={body:controllerBody,pin:H.pin(controllerBody)};
  const workflowMarker=I.workflowTemplate.body.match(/^[ ]*CONTROLLER_PIN=None$/m);
  need(workflowMarker,"Missing exact indented workflow marker");
  const workflowBody=I.workflowTemplate.body.replace(workflowMarker[0],
    workflowMarker[0].replace("None",JSON.stringify(controller.pin)));
  need(workflowBody!==I.workflowTemplate.body,"Missing disabled workflow template");
  const workflow={body:workflowBody,pin:H.pin(workflowBody)};
  return {provider,selection,guard,config,input_map,hosted_plan,controller,workflow,
    transport_tests,added_texts:additions,files,
    final_counts:{providers:96,original:83,local:13,context:207,nodes:101,edges:179,
      files:files.length,mandatory_preflights:[14,8,22,10,14]},
    execution_authorized:false,native_calls:0,provider_replays:0};
};
