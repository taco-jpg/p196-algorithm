function checkWholeGuard36Core(input,readText,H,applyDelta){
 const rows=[],ok=(name,pass,detail)=>rows.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const pinEq=(a,b)=>!!a&&!!b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const eq=(a,b)=>H.canonical(a)===H.canonical(b),json=x=>JSON.stringify(x,null,2)+"\n",raw=p=>readText(p.git_blob),doc=p=>JSON.parse(raw(p)),R=input.references;
 for(const[k,p]of Object.entries(R))ok("Complete saved UTF8 identity: "+k,pinEq(H.textPin(raw(p)),p));
 const I=doc(R.interface),M=doc(R.manifest),S=doc(R.selection),A=doc(R.authority),PM=doc(R.parent_manifest),PS=doc(R.parent_selection),PA=doc(R.parent_authority),V=raw(R.validate),C=raw(R.controller),PC=raw(R.parent_controller),W=raw(R.workflow),PW=raw(R.parent_workflow),ctx=doc(R.current960),Z=doc(R.zero_entry35),F=doc(R.failure35);
 const inversePairs=[
 ["controller",R.controller_inverse,R.parent_controller,R.controller],
 ["workflow",R.workflow_inverse,R.parent_workflow,R.workflow],
 ["validate",R.validate_inverse,R.parent_validate,R.validate],
 ["main",R.main_inverse,R.parent_main,R.main],
 ["finalizer",R.finalizer_inverse,R.parent_finalizer,R.finalizer]];
 for(const[name,p,b,a]of inversePairs){
  const d=doc(p);
  ok(name+" whole before bytes",d.whole_before===raw(b)&&pinEq(d.before_pin,b));
  ok(name+" whole after bytes",d.whole_after===raw(a)&&pinEq(d.after_pin,a));
  let x=d.whole_before;
  for(let j=0;j<d.regions.length;j++){const r=d.regions[j];ok(name+" forward region "+j,x.slice(r.start_utf16,r.start_utf16+r.before.length)===r.before);x=x.slice(0,r.start_utf16)+r.after+x.slice(r.start_utf16+r.before.length);}
  ok(name+" complete forward exact",x===raw(a));
  for(let j=d.regions.length-1;j>=0;j--){const r=d.regions[j];ok(name+" inverse region "+j,x.slice(r.start_utf16,r.start_utf16+r.after.length)===r.after);x=x.slice(0,r.start_utf16)+r.before+x.slice(r.start_utf16+r.after.length);}
  ok(name+" complete reverse exact",x===raw(b));
 }
 const extract=s=>{const a=[...s.matchAll(/^(?:def|class)\s+([A-Za-z_][A-Za-z_0-9]*)[(:]/gm)];return Object.fromEntries(a.map((m,i)=>[m[1],s.slice(m.index,i+1<a.length?a[i+1].index:s.length)]));};
 const beforeFns=extract(PC),afterFns=extract(C),changed=["activation_guard","validate_inputs","finalize_prior_cloud_inventory","main"];
 ok("Same35 top-level function/class symbols",Object.keys(beforeFns).length===35&&eq(Object.keys(beforeFns),Object.keys(afterFns)));
 for(const name of Object.keys(beforeFns).filter(n=>!changed.includes(n)))ok("Literal protected function/class: "+name,beforeFns[name]===afterFns[name]);
 ok("Activation guard changes only current temp filename",afterFns.activation_guard===beforeFns.activation_guard.replace('original-guard35-ACTIVATE.json','original-guard36-ACTIVATE.json'));
 ok("Main changes only four generation labels",raw(R.main)===raw(R.parent_main).replace('original-guard35-restored-cache-','original-guard36-restored-cache-').replace('ORIGINAL_GUARD35_SOURCE_BUILD','ORIGINAL_GUARD36_SOURCE_BUILD').replace('P196_ORIGINAL_GUARD35_FRESH_CACHE_V1','P196_ORIGINAL_GUARD36_FRESH_CACHE_V1').replace('P196_ORIGINAL_GUARD35_COMPLETE_BATCH_V1','P196_ORIGINAL_GUARD36_COMPLETE_BATCH_V1'));
 ok("Finalizer changes only inventory generation",raw(R.finalizer)===raw(R.parent_finalizer).replace('P196_GUARD35_ARTIFACT_RETAINED_CLOUD_OMISSION_INVENTORY_V1','P196_GUARD36_ARTIFACT_RETAINED_CLOUD_OMISSION_INVENTORY_V1'));
 ok("Complete exception/finally tail literal",C.slice(C.lastIndexOf('if __name__=="__main__":'))===PC.slice(PC.lastIndexOf('if __name__=="__main__":')));
 for(const name of ["validate","main","finalizer"])ok("Complete reviewed "+name+" component embedded once",C.split(raw(R[name])).length===2);
 const vi=doc(R.validate_inverse),correction=doc(R.measured_inverse);
 ok("Eight current validator regions",vi.regions.length===8);
 ok("Initial two regions exactly reviewed measured correction",eq(vi.regions.slice(0,2),correction.regions));
 ok("Current new history block exactly whole-read text",vi.regions[5].after===input.exact_historical35_block);
 let afterCorrected=raw(R.measured_validate);
 for(const r of vi.regions.slice(2)){ok("New namespace/history region exact before: "+r.label,afterCorrected.slice(r.start_utf16,r.start_utf16+r.before.length)===r.before);afterCorrected=afterCorrected.slice(0,r.start_utf16)+r.after+afterCorrected.slice(r.start_utf16+r.before.length);}
 ok("Current validator equals closed correction plus six current regions",afterCorrected===V);
 const mapText=s=>s.match(/    uninvoked_source_successors=(\{[\s\S]*?\})\n    for row,old in zip/)[1];
 ok("Seven-successor map literal from closed correction",mapText(V)===mapText(raw(R.measured_validate)));
 const successors=JSON.parse(mapText(V));
 for(const row of ctx.guard34_uninvoked)ok("Current literal mapping still joins old uninvoked "+row.index,M.build_order.some(t=>t.module===row.module&&t.source.git_blob===(successors[row.source.git_blob]||row.source.git_blob))&&!ctx.excluded_source_ids.includes(row.source.git_blob));
 const oldLoop=raw(R.measured_validate).slice(raw(R.measured_validate).indexOf('    for row,old in zip(consumed["guard34_uninvoked"]'),raw(R.measured_validate).indexOf('    targets=m["build_order"];ids='));
 const newLoop=V.slice(V.indexOf('    for row,old in zip(consumed["guard34_uninvoked"]'),V.indexOf('    preentry35_snapshot='));
 ok("Complete original34 uninvoked predicate literal",oldLoop===newLoop);
 const DI=doc(R.data_inverse_index);
 ok("Exactly three changed and four byte-literal data documents",DI.changed.length===3&&DI.unchanged.length===4);
 for(const e of DI.changed){
  const d=doc(e.inverse),before=doc(e.before),after=doc(e.after);
  ok(e.name+" data inverse before and after bindings",pinEq(d.before,e.before)&&pinEq(d.after,e.after));
  ok(e.name+" entire structured forward serialization",json(applyDelta(before,d.delta,false))===raw(e.after));
  ok(e.name+" entire structured inverse serialization",json(applyDelta(after,d.delta,true))===raw(e.before));
 }
 for(const e of DI.unchanged)ok("Literal retained current35 data: "+e.name,pinEq(e.before,e.after)&&pinEq(e.after,I.artifacts[e.name])&&pinEq(H.textPin(raw(e.after)),e.after));
 const allowed={
 manifest:["schema","task","workflow_path","checkpoint_root","activation_path","owner_freeze","selection","guard35_pre_entry_snapshot"],
 selection:["schema","task","workflow_path","checkpoint_root","activation_path","owner_freeze","guard35_pre_entry_snapshot"],
 authority:["status","execution_authorized","task","manifest","selection","workflow_path","checkpoint_root","activation_path","owner_freeze","guard35_pre_entry_snapshot"]};
 for(const[name,b,a]of [["manifest",PM,M],["selection",PS,S],["authority",PA,A]]){
  const diffKeys=[...new Set([...Object.keys(b),...Object.keys(a)])].filter(k=>!eq(b[k],a[k]));
  ok(name+" exact authorized changed top-level fields",eq(diffKeys.slice().sort(),allowed[name].slice().sort()));
  for(const key of Object.keys(b).filter(k=>!allowed[name].includes(k)))ok(name+" inherited field literal: "+key,eq(b[key],a[key]));
  const expectedOwner={...b.owner_freeze,source_entry_owner:b.owner_freeze.source_entry_owner.replace("Guard35","Guard36"),root_current_ownership_record_scope:b.owner_freeze.root_current_ownership_record_scope.replace("Guard35","Guard36"),current_original35_pre_entry_closure:R.zero_entry35};
  ok(name+" exact current owner scope and no new source owner",eq(a.owner_freeze,expectedOwner));
 }
 ok("Manifest and selection whole shared fields",eq(Object.fromEntries(Object.entries(M).filter(([k])=>!["schema","selection"].includes(k))),Object.fromEntries(Object.entries(S).filter(([k])=>!["schema","status"].includes(k)))));
 ok("New manifest schema exact validator literal",M.schema==="P196_ORIGINAL_GUARD36_NATIVE_MANIFEST_V1"&&V.includes('m["schema"]=="'+M.schema+'"'));
 ok("New selection schema exact validator literal",S.schema==="P196_ORIGINAL_GUARD36_EXACT_SELECTION_V1"&&V.includes('selection["schema"]=="'+S.schema+'"'));
 ok("Selection fixed nineteen status remains exact",S.status==="FIXED_NINETEEN_SOURCES_DISABLED_UNTIL_ROOT_AUTHORITY"&&V.includes('selection["status"]=="'+S.status+'"'));
 ok("Authority schema generic unchanged and disabled",A.schema===PA.schema&&A.status==="DISABLED_REVIEW_REQUIRED"&&A.execution_authorized===false);
 ok("Fresh task/path generation exact",M.task===S.task&&M.task===A.task&&M.task==="root494839-original-guard36"&&M.checkpoint_root==="research/checkpoints/494839-original-guard36"&&M.workflow_path===".github/workflows/research-494839-original-guard36-once.yml"&&M.activation_path===M.checkpoint_root+"/ACTIVATE.json");
 ok("Current manifest selection authority pin joins",pinEq(M.selection,R.selection)&&pinEq(A.manifest,R.manifest)&&pinEq(A.selection,R.selection));
 const shared=V.slice(V.indexOf("    shared=("),V.indexOf('    require(all(m[k]==a[k]'));
 const sharedKeys=[...shared.matchAll(/"([^"]+)"/g)].map(x=>x[1]);
 for(const key of sharedKeys)ok("Literal validator current shared input: "+key,eq(M[key],A[key]));
 const expectedCounts=JSON.parse(V.match(/    expected_counts=(\{[^\n]+\})/)[1]);
 ok("All runtime count predicates match actual immutable data",eq(M.counts,expectedCounts)&&eq(M.counts,I.counts));
 ok("Exact source nineteen75types61audits232310/99038",M.build_order.length===19&&M.build_order.reduce((s,t)=>s+t.source.bytes,0)===232310&&M.build_order.reduce((s,t)=>s+t.public_type_audit.source.bytes,0)===99038&&M.build_order.reduce((s,t)=>s+t.public_type_count,0)===75&&M.build_order.reduce((s,t)=>s+t.audits.length,0)===61);
 ok("Exact current source and imported-driver table literal from original35",eq(M.build_order,PM.build_order)&&eq(S.build_order,PS.build_order));
 ok("All current sources are fresh against unchanged960",ctx.excluded_source_ids.length===960&&new Set(ctx.excluded_source_ids).size===960&&M.build_order.every(t=>!ctx.excluded_source_ids.includes(t.source.git_blob))&&eq(A.source_ids,M.build_order.map(t=>t.source.git_blob))&&eq(A.new_guard_source_ids,A.source_ids));
 ok("Original34 current960 authority remains the exact input",pinEq(M.current_consumption_context,R.current960)&&V.includes('consumed["status"]=="CURRENT_AFTER_COMPLETE_ORIGINAL34_PARTITION"'));
 ok("Official runtime/limits remain byte-structural literal",eq(M.runtime,PM.runtime)&&eq(M.limits,PM.limits)&&eq(M.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1}));
 ok("No prior provider or audit rerun authorities",A.dependency_cache_rebuild_authorized===false&&eq(A.dependency_cache_source_ids,[])&&A.source_invocations_per_identity_in_this_run===1&&["new_external_archive_acquisitions","root361_new_full_public_type_credit","restored_provider_compiler_invocations","prior_imported_type_audit_reexecutions","old_archive_downloads","old_original_endpoint_requests","historical_registry_or_ledger_writes"].every(k=>A[k]===0)&&A.automatic_retry_allowed===false&&A.separate_official_object_checker===false);
 ok("Same58 provider copy counts and original scopes",A.prior_qualified_objects_copied===58&&A.saved_git_qualified_objects_copied===58&&A.native_qualified_objects_copied===33&&A.root361_qualified_objects_copied===25&&M.counts.restored_object_bytes===38653904&&eq(M.global_qualification_policy,PM.global_qualification_policy));
 const sourceDataSchemas={bundle:"P196_ORIGINAL_GUARD35_COMPLETE_SOURCE_BUNDLE_V1",types:"P196_ORIGINAL_GUARD35_75_COMPLETE_PUBLIC_TYPES_V1",graph:"P196_ORIGINAL_GUARD35_EXACT_DEPENDENCIES_V1"};
 for(const[name,schema]of Object.entries(sourceDataSchemas))ok("Literal retained input schema "+name,doc(I.artifacts[name]).schema===schema&&V.includes('"'+schema+'"'));
 const expectedSnap={closure:R.zero_entry35,controller_failure:R.failure35};
 for(const[name,d]of [["manifest",M],["selection",S],["authority",A]])ok(name+" exact latest35 zero-entry snapshot",eq(d.guard35_pre_entry_snapshot,expectedSnap));
 const facts={failed_in_validate_inputs_before_restoration:true,official_sdk_install_started:false,source_processes:0,provider_processes:0,imported_type_processes:0,consumed_source_ids:[],new_object_admissions:0,new_full_type_admissions:0,actual_result_observer_invocations:0};
 const historicalPredicate=(z,f,targets)=>z.schema==="P196_ROOT_ORIGINAL35_PRE_ENTRY_CLOSURE_V1"&&z.status==="CLOSED_ORIGINAL35_PRE_ENTRY_FAILURE_ZERO_SOURCE_OR_TYPE_ENTRY"&&z.repository==="taco-jpg/p196-algorithm"&&z.task==="root494839-original-guard35"&&z.run_id===53101158695&&z.job_id===164434244347&&z.attempt===1&&z.workflow_run_number===1&&z.source_result_partition_complete===false&&eq(z.execution_facts,facts)&&eq(z.findings,[])&&z.checks.every(r=>r.ok===true)&&eq(z.unchanged_consumption_context,M.current_consumption_context)&&pinEq(z.unchanged_qualified_pool,R.actual58)&&eq(z.controller_failure,M.guard35_pre_entry_snapshot.controller_failure)&&f.schema==="P196_ORIGINAL_GUARD_CONTROLLER_FAILURE_V1"&&f.error_type==="RuntimeError"&&eq(f.confirmed_process_starts,[])&&eq(f.consumed_markers,[])&&f.automatic_retry_allowed===false&&f.historical_registry_or_ledger_writes===0&&f.message==="Fourteen original blocked identities stay unentered; only the four exact reviewed proof-only successors replace their current owners"&&z.unentered_selected_sources.length===targets.length&&targets.length===19&&z.unentered_selected_sources.every((r,i)=>r.index===i&&r.module===targets[i].module&&eq(r.source,targets[i].source)&&eq(r.driver,targets[i].public_type_audit.source)&&r.status==="NOT_STARTED_DUE_TO_PRE_ENTRY_CONTROLLER_FAILURE");
 ok("Every new historical35 predicate holds on saved actual fields",historicalPredicate(Z,F,M.build_order));
 for(let n=0;n<19;n++){const r=Z.unentered_selected_sources[n],t=M.build_order[n];ok("Unentered original35 subject "+n+" exact module/source/driver/status",r.index===n&&r.module===t.module&&pinEq(r.source,t.source)&&pinEq(r.driver,t.public_type_audit.source)&&r.status==="NOT_STARTED_DUE_TO_PRE_ENTRY_CONTROLLER_FAILURE");}
 ok("Historical closure and failure are retained as complete bytes",V.includes('(OUT/"ROOT_ORIGINAL35_PRE_ENTRY_CLOSURE.json").write_bytes(preentry35_raw)')&&V.includes('(OUT/"ORIGINAL35_CONTROLLER_FAILURE.json").write_bytes(failure35_raw)'));
 ok("INPUTS_VERIFIED receives exact latest35 snapshot",V.includes('"guard35_pre_entry_snapshot":m["guard35_pre_entry_snapshot"]'));
 ok("No imaginary original35 BATCH/cache lookup added",!vi.regions[5].after.includes("BATCH_RECEIPT")&&!vi.regions[5].after.includes("FRESH_CACHE")&&!vi.regions[5].after.includes("adopted_guard35"));
 const cases=[];
 const caseCheck=(name,z,f,targets,expected)=>cases.push({name,kind:"SYNTHETIC_PURE_JS_LITERAL_HISTORY_PREDICATE_NO_NATIVE",observed:historicalPredicate(z,f,targets),expected,pass:historicalPredicate(z,f,targets)===expected});
 caseCheck("Exact saved original35 zero-entry history",Z,F,M.build_order,true);
 caseCheck("Nonzero source entry contradicts zero-entry authority",{...Z,execution_facts:{...Z.execution_facts,source_processes:1}},F,M.build_order,false);
 caseCheck("Consumed marker contradicts actual failure boundary",Z,{...F,consumed_markers:["source_0/SOURCE_CONSUMED.json"]},M.build_order,false);
 const badRows=M.build_order.map((t,i)=>i===0?{...t,source:M.build_order[1].source}:t);
 caseCheck("Changed selected source cannot borrow unentered history",Z,F,badRows,false);
 caseCheck("Source result partition cannot be invented",{...Z,source_result_partition_complete:true},F,M.build_order,false);
 ok("Five focused zero-entry history cases pass",cases.length===5&&cases.every(c=>c.pass));
 ok("New data does not change omission or helper bytes",DI.unchanged.every(e=>pinEq(e.before,e.after))&&eq(M.saved_carrier_catalog,PM.saved_carrier_catalog)&&eq(M.restoration_helper,PM.restoration_helper)&&eq(M.adopted_guard34_helper,PM.adopted_guard34_helper)&&eq(M.adopted_guard34_descriptor,PM.adopted_guard34_descriptor));
 ok("Current artifact declaration uses literal historical copy schema",I.actual_result_contract.current_changes.copied_original34_result_schema_retained==="P196_GUARD35_ADOPTED_GUARD34_COPY_RESULT_V1"&&C.includes('"P196_GUARD35_ADOPTED_GUARD34_COPY_RESULT_V1"'));
 ok("Fresh native origins schemas and output directory are current36",raw(R.main).includes('ORIGINAL_GUARD36_SOURCE_BUILD')&&raw(R.main).includes('P196_ORIGINAL_GUARD36_FRESH_CACHE_V1')&&raw(R.main).includes('P196_ORIGINAL_GUARD36_COMPLETE_BATCH_V1')&&C.includes('p196-original-guard36-')&&C.includes('p196-original-guard36-inputs-'));
 ok("Current activation temp filename reader/writer",afterFns.activation_guard.includes('original-guard36-ACTIVATE.json')&&W.includes('original-guard36-ACTIVATE.json')&&!afterFns.activation_guard.includes('original-guard35-ACTIVATE.json'));
 ok("Required staged controller uppercase path",C.includes('CHECKPOINT_ROOT+"/CONTROLLER.py"')&&I.primary_paths.controller===M.checkpoint_root+"/CONTROLLER.py");
 ok("Disabled template cannot activate",doc(R.template).status==="DISABLED_TEMPLATE_NOT_ACTIVATION"&&doc(R.template).stage_commit===null);
 const expectedWorkflow=PW.replaceAll("guard35","guard36").replace('CONTROLLER_PIN='+JSON.stringify(R.parent_controller),'CONTROLLER_PIN='+JSON.stringify(R.controller));
 ok("Whole workflow only generation and controller pin",W===expectedWorkflow);
 return{schema:"P196_GUARD36_WHOLE_CURRENT_CORE_DISTINCT_CHECKS_V1",status:rows.every(r=>r.pass)?"CLOSED_CURRENT_DISABLED_CORE_FINAL_FREEZE_PENDING":"OPEN_FINDINGS",comparisons:rows.length,findings:rows.filter(r=>!r.pass),rows,focused_history_cases:cases,execution:{native:0,python:0,source:0,driver:0,provider:0,controller:0,original_endpoints:0,refs:0,activation:0}};
}
