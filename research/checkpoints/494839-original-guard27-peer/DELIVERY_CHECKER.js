function checkGuard27Delivery(I,R,H){
 const checks=[],eq=(name,a,b)=>checks.push({name,pass:H.equal(a,b)}),ok=(name,p)=>checks.push({name,pass:!!p}),P=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256}),J=n=>JSON.parse(I[n].raw);
 for(const [n,w]of Object.entries(I)){eq("Delivery text identity "+n,H.textPin(w.raw),P(w.pin));ok("Delivery text whole readback "+n,w.readback===true);}
 const api=J("final_api"),index=J("final_index"),map=J("final_map"),append=J("final_append"),handoff=J("final_handoff"),intf=J("interface"),m=J("manifest"),rows=map.entries.concat(append.entries);
 eq("Complete author path count",rows.length,58);eq("Unique author blob count",new Set(rows.map(r=>r.sha)).size,55);eq("Unique author path count",new Set(rows.map(r=>r.path)).size,58);
 eq("Whole readback coverage",Object.keys(R).sort(),Array.from(new Set(rows.map(r=>r.sha))).sort());
 for(const r of rows){
   eq("Readback identity "+r.path,R[r.sha]?.pin,{git_blob:r.sha,bytes:r.bytes,sha256:r.sha256});
   ok("Complete readback "+r.path,R[r.sha]?.readback===true);
   ok("Checkpoint/workflow text placement "+r.path,r.path.startsWith(map.root+"/")||r.path===".github/workflows/research-494839-original-guard27-once.yml");
   ok("No activation or binary placement "+r.path,!r.path.endsWith("/ACTIVATE.json")&&!/\.(olean|zip|gz)$/.test(r.path));
 }
 for(const n of ["controller","authority","workflow","manifest","selection","template"]){
   eq("Author API primary "+n,api.subject.primary[n],P(I[n].pin));
   eq("Index primary "+n,index.primary[n],P(I[n].pin));
   eq("Handoff primary "+n,handoff.primary[n],P(I[n].pin));
   eq("Interface primary "+n,intf.primary[n],P(I[n].pin));
 }
 for(const n of ["controller","authority","workflow"]){
   const path=n==="workflow"?".github/workflows/research-494839-original-guard27-once.yml":map.root+"/"+(n==="authority"?"AUTHORITY.json":"controller.py");
   const row=map.entries.find(r=>r.path===path);eq("Primary physical path "+n,row?.sha,I[n].pin.git_blob);
   const suffix=n==="controller"?"controller.py.txt":n==="authority"?"authority.json":"workflow.yml.txt";
   const history=map.entries.find(r=>r.path===map.root+"/disabled_history/"+suffix);eq("Disabled history retained "+n,history?.sha,I[n].pin.git_blob);
 }
 eq("API interface",api.subject.interface,P(I.interface.pin));eq("Index API",index.api,P(I.final_api.pin));eq("Index interface",index.interface,P(I.interface.pin));eq("Handoff API",handoff.api,P(I.final_api.pin));eq("Handoff INDEX",handoff.index,P(I.final_index.pin));eq("Handoff MAP",handoff.map,P(I.final_map.pin));
 eq("API exact counts",api.counts,m.counts);eq("Index exact counts",index.counts,m.counts);eq("Handoff exact counts",handoff.counts,m.counts);
 eq("Source authority all seven",api.full_source_and_type_authority.subjects,m.source_reviews.subjects);
 for(const [k,n]of [["bundle","source_bundle"],["complete_91_types","public_types"],["seven_target_intake","intake"],["exact_47_module_cone","current_dependency_bindings"],["current_owner_qualification","current_owner_qualification"]])eq("Full source authority "+k,api.full_source_and_type_authority[k],P(I[n].pin));
 for(const [k,n]of [["validation","validate"],["main","main"],["finalizer","finalizer"]])eq("Current code component "+k,api.current_components[k],P(I[n].pin));
 for(const [k,n]of [["controller","controller_inverse"],["workflow","workflow_inverse"],["data","data_inverse"],["additive_restorer","inverse"],["main","main_inverse"],["validation","validate_inverse"],["finalizer","finalizer_inverse"]])eq("Whole inverse "+k,api.whole_inverses[k],P(I[n].pin));
 eq("API exact actual-result contract",api.actual_result_contract,intf.actual_result_contract);
 eq("No expected results as evidence",api.actual_result_contract.no_expected_outcomes_as_evidence,true);
 eq("Current intake7",api.actual_result_contract.fixed_current_subjects,7);eq("Current fulltypes91",api.actual_result_contract.expected_current_full_types,91);eq("Current audits44",api.actual_result_contract.expected_current_ordered_audits,44);
 eq("Unchanged prior38 omission scope",api.actual_result_contract.cloud_inventory.scope,"PRIOR38_PROVIDER_PAYLOADS_ONLY");eq("Omission count38",api.actual_result_contract.cloud_inventory.expected_omitted_payloads,38);
 eq("New source/type/object no omissions",api.actual_result_contract.cloud_inventory.new_source_type_object_payloads_omitted,0);
 eq("Both additions fully emitted",api.actual_result_contract.cloud_inventory.adopted_guard25_saved_object.retained_and_fully_emitted&&api.actual_result_contract.cloud_inventory.adopted_guard26_saved_object.retained_and_fully_emitted,true);
 eq("No archive acquisition",api.restoration.new_archive_acquisition,0);eq("No original source replay",api.restoration.old_source_replay,0);eq("No original type replay",api.restoration.old_imported_type_replay,0);
 eq("Original26 adoption reference",api.parent.actual26_adoption,P(I.authority_adoption.pin));eq("Consumption936",api.consumption.count,936);eq("Original partition retained",[api.consumption.actual26_entered,api.consumption.actual26_admitted,api.consumption.actual26_rejected,api.consumption.actual26_uninvoked],[2,1,1,4]);
 eq("Source/type scope identical final delivery",m.build_order.map(t=>({source:t.source,driver:t.public_type_audit.source})),J("source_bundle").rows.map(r=>({source:r.source,driver:r.driver.source})));
 const findings=checks.filter(c=>!c.pass);
 return{schema:"P196_GUARD27_INDEPENDENT_FINAL_AUTHOR_DELIVERY_CHECKS_V1",comparisons:checks.length,checks,findings,readback:{placements:58,unique_blobs:55,all_whole_text:true},execution:{source:0,provider:0,controller:0,type_audit:0,original_endpoints:0,binary:0,refs:0}};
}
