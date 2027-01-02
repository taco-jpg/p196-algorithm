function checkHistoryPairAssembly(I,H){
 const out=[],canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const same=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const need=(b,l)=>{out.push({label:l,passed:!!b});if(!b)throw Object.assign(Error(l),{results:out});};
 const parse=eval("("+I.fnParser+")"),assign=eval("("+I.assignmentParser+")"),build=eval("("+I.builder+")");
 const current=build(I.buildInput);
 need(current.code===I.controller,"exact deterministic controller assembly");
 let inverse=I.controller;
 for(let i=current.operations.length-1;i>=0;i--){const o=current.operations[i];if(o.kind==="literal_all"){need(o.positions_after_utf16.length===o.occurrences,"inverse literal count "+i);for(const at of o.positions_after_utf16.slice().reverse()){need(inverse.slice(at,at+o.after.length)===o.after,"inverse positioned literal "+i+"/"+at);inverse=inverse.slice(0,at)+o.before+inverse.slice(at+o.after.length);}}else{const at=o.start_utf16;need(inverse.slice(at,at+o.after.length)===o.after,"inverse unique span "+i);inverse=inverse.slice(0,at)+o.before+inverse.slice(at+o.after.length);}}
 need(inverse===I.base,"complete inverse to actual executed current20");
 const oldFns=parse(I.base),newFns=parse(I.controller),newMap=new Map(newFns.map(f=>[f.name,f]));
 need(newMap.size===newFns.length,"unique top-level Python function names");
 const changed=new Set(["validate_accepted_collision_originals","validate_accepted_current17_copies","validate_legacy_copy_catalog","hydrate_providers","build_imported_audit","preflight","await_root_bindings","root_file_creation_authority","preserve_initial_context","main"]);
 for(const f of oldFns){need(newMap.has(f.name),"old function retained "+f.name);if(f.name==="upload_package")need(newMap.get(f.name).text===f.text.replaceAll("original196-full-collision-reached-path-one-source-current20-artifact-only","original196-history-obstructions-four-source-current23-artifact-only"),"upload artifact stem only");else if(!changed.has(f.name))need(newMap.get(f.name).text===f.text,"literal inherited function "+f.name);}
 const helper=I.part02Helper.replace(/\bZERO_ENTRY_POLICY\b/g,"H10_ACCEPTED_ORIGINAL_POLICY");
 need(I.controller.split(helper).length-1===1,"complete Part02 helper exact after historical-global alias");
 for(const f of parse(helper))need(newMap.get(f.name)?.text.trimEnd()===f.text.trimEnd(),"exact reused Part02 helper "+f.name);
 for(const f of current.imported_functions)need(I.controller.includes(f.after)&&newMap.get(f.name)?.text.trimEnd()===f.after.trimEnd(),"exact accepted history qualifier "+f.name);
 for(const n of ["PINNED_RUNTIME","PINNED_CHECKER","PINNED_LIMITS","COPY_RUNTIME","PROVIDER_SPECS","COPY_AUTHORITIES","GLOBAL_ENTRY_PREFIX","CONTINUATION_PREFIX","ZERO_ENTRY_POLICY","CONTINUED_SOURCES","OWNER_ANCHOR"]){
   need(assign(I.controller,n).text===assign(I.base,n).text,"unchanged original constant "+n);
 }
 need(assign(I.controller,"TARGET_SOURCES").expression.includes("8caeee1750a4a215143583713f785010618b5e02")&&assign(I.controller,"TARGET_SOURCES").expression.includes("8cc71805ad7009bd698a8f78d9960bd8eceff325"),"two exact fresh source pins");
 need(I.catalog.sources.length===4&&I.providers.count===23,"current exact4/23");
 need(!I.providers.compiled_proof_providers.some(p=>p.module.endsWith("Part03")),"Part03 never installed");
 const critical={
  preflight:['len(TARGETS) != 4 or len(TARGET_SPECS) != 4','CONTINUED_SOURCES != () or index not in (1, 2, 3, 4)','CATALOG["audit_vector"] != [1, 10, 7, 2]','[b["source_directive"] for b in target["audit_bindings"]] != directives'],
  root_file_creation_authority:['len(ids) > 4','"schema", "repository", "run_id", "run_attempt", "head", "manifest", "entries"'],
  await_root_bindings:['len(INITIAL_PROVIDER_MODULES) != 23'],
  hydrate_providers:['len(PROVIDER_PINS) != 23 or len(INITIAL_PROVIDER_MODULES) != 23','COLLISION_COPIED_PROVIDERS[:1]','CURRENT17_COPIED_PROVIDERS[1:]','(PART02_PROVIDER_SPEC, validate_part02_original_pass)'],
  validate_legacy_copy_catalog:['len(available) != 23 or len(proof_edges) != 14','PROVIDERS["compiled_proof_providers"] != COMPILED_PROVIDER_SPECS'],
  validate_mod11_original_pass:['binding["owner_anchor"] == old_m["owner_anchor"]','admission["arguments"]["comment_id"] == old_m["owner_anchor"]','value(admission["original_response"])["id"] == old_m["owner_anchor"]','owner["id"] == old_m["owner_anchor"]'],
  validate_d434_original_pass:['original_p["accepted_pairs"] == PROVIDER_SPECS[:10]'],
  validate_part02_original_pass:['validate_h10_current14_physical_copy(0, records)']
 };
 for(const[n,fragments]of Object.entries(critical))for(const fragment of fragments)need(newMap.get(n).text.includes(fragment),"actual Python path "+n+" / "+fragment);
 for(const n of ["validate_mod11_original_pass","validate_history_original_pass","validate_d434_original_pass","validate_part01_original_pass","validate_h10_current14_original_records"])need(!/\bOWNER_ANCHOR\b/.test(newMap.get(n).text),"historical qualifier avoids current owner "+n);
 need(!newMap.get("validate_part02_original_pass").text.includes("validate_part03"),"Part02 independent of Part03 qualifier");
 need(I.controller.includes("PART02_COPY_VALIDATED = False")&&I.controller.includes("PART03_COPY_VALIDATED = False"),"copy flags explicit false before validation");
 need(newMap.get("configure_deadline").text===oldFns.find(f=>f.name==="configure_deadline").text,"all finite wall accounting literal");
 need(I.budget.selected_sources===4&&I.budget.copied_provider_count===23&&I.budget.native_processes_maximum===12,"derived native twelve-process accounting");
 need(I.budget.per_target_reserve_seconds===5260&&I.budget.final_reserve_seconds===1010&&I.budget.entry_cutoff_seconds_after_job_start===13530,"unchanged finite target/final cutoff arithmetic");
 need(I.budget.metadata_request_entry_reserve===150&&I.budget.http_hard_maximum===750,"unchanged request reserve/cap distinction");
 need(I.manifest.owner_anchor===8297535583,"literal current live owner");
 need(I.manifest.activation_policy.sole_added_activation_file===I.manifest.prefix+"/ACTIVATE.json","current exact activation path");
 need(I.manifest.source_selection.count===4&&same(I.manifest.source_selection.same_run_edges,I.catalog.selected_target_dependencies)&&same(I.manifest.source_selection.same_run_edges.map(e=>[e.consumer_index,e.provider_index]),[[4,3],[4,2]]),"manifest exact four targets and two same-run edges");
 need(I.manifest.source_selection.required_copied_union===23&&I.manifest.source_selection.retained_unused_copies===0,"manifest exact minimal copy context");
 need(same(I.manifest.runtime,I.baseManifest.runtime)&&same(I.manifest.checker,I.baseManifest.checker)&&same(I.manifest.limits,I.baseManifest.limits),"runtime checker and all process limits unchanged");
 need(I.manifest.cohort_budget_seconds===19800&&I.manifest.job_timeout_seconds===21600&&I.manifest.maximum_artifacts===16,"cohort/job/artifact caps unchanged");
 need(same(I.manifest.allowed_axioms,I.baseManifest.allowed_axioms)&&same(I.manifest.preservation,I.baseManifest.preservation),"axiom and preservation policies literal");
 need(I.manifest.review_evidence.gap_source_peer.git_blob==="2a20ea978ba5d47157ef1a9a76735443d05100d6"&&I.manifest.review_evidence.bad_source_peer.git_blob==="c3e80eb69bf9dea671e95da614237f04b0436eb0","both current exact closed source peers");
 need(I.manifest.review_evidence.safe_history_pair_peer.git_blob==="e625529c33bcdcc77cc261a42dac54ccbde73209","closed exact safe-history pair source peer");
 need(assign(I.controller,"TARGET_SOURCES").expression.includes("ee5198cc2dae7b14bb2b6075bf717bf83cae8238")&&assign(I.controller,"TARGET_SOURCES").expression.includes("b832173d2245d747840f2706c2589c1295170d18"),"two exact added reviewed source pins");
 need(newMap.get("preflight").text.includes("len(diagnostic[\"lines\"]) != [0, 0, 163, 6][index - 1]")&&newMap.get("preflight").text.includes("expected_edges = SELECTED_DEPENDENCY_EDGES"),"exact diagnostics and selected-edge gate");
 need(I.budget.modeled_controller_artifacts===11&&I.budget.modeled_total_including_fallback===12&&I.budget.all_four_worst_case_completion_guaranteed===false,"honest four-target finite budget");
 return {schema:"HISTORY_FOUR_ASSEMBLED_CONTROL_STATIC_V1",count:out.length,all_passed:true,results:out,python_executed:false};
}