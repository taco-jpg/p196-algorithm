function makeInputs(){
 const cp=x=>JSON.parse(JSON.stringify(x)), ids=load(N+"ids"), b=load(N+"baseline_globals"),R=load(N+"pinned_roles"),E=load(N+"extra_pinned_roles"),P=load(N+"root_source_review_pins");
 const pin=s=>load(N+"pin_"+s), text=o=>JSON.stringify(o,null,2)+"\n";
 const desc=cp(load(N+"descriptor_draft"));
 desc.current_source_review=P.source_review;desc.current_source_checks=P.source_checks;
 const files=[
 ["source/"+ids.module.replaceAll(".","/")+".lean",R.target_source],
 ["history/FIFTH_SOURCE_PACKET.json",R.target_packet],
 ["history/FIFTH_SOURCE_API.json",R.target_api],
 ["history/FIFTH_SOURCE_INVERSE.json",R.target_inverse],
 ["history/FIFTH_SOURCE_DEPENDENCIES.json",R.target_dependencies],
 ["history/FIFTH_INITIAL_DRAFT.lean",R.target_draft],
 ["reviews/FIFTH_SOURCE_PEER.json",P.source_review.git_blob],
 ["reviews/FIFTH_SOURCE_CHECKS.json",P.source_checks.git_blob],
 ["reviews/FIFTH_SOURCE_CUSTODY.json",P.source_custody.git_blob],
 ["reviews/CARRY624_ROOT_ADMISSION.json",R.input_root],
 ["reviews/CARRY_ROOT_PROOF_ACCEPTANCE.json",E.carry_root],
 ["reviews/TAIL_ROOT_PROOF_ACCEPTANCE.json",E.tail_proof],
 ["reviews/TAIL623_ROOT_ADMISSION.json",E.tail_root],
 ["reviews/CURRENT_INPUT_HELPER_PEER.json",E.helper_peer],
 ["reviews/CURRENT_INPUT_CONTRACT.json",E.consumption_contract],
 ["reviews/CARRY624_INPUT_CUSTODY.json",E.input_custody],
 ["dependencies/COMPLETE_ACCEPTED104.json",R.input_dependencies],
 ["component/CURRENT_INPUT_BINDINGS.json",E.input_bindings],
 ["specification/FIFTH_TARGET_DESCRIPTOR.json",G.textPin(text(desc)).git_blob]
 ].map(([path,s])=>({path,pin:pin(s)||G.textPin(text(desc)),text:path.startsWith("specification/")?text(desc):load(N+"body_"+s)}));
 if(files.some(f=>typeof f.text!=="string"||G.textPin(f.text).git_blob!==f.pin.git_blob))throw Error("bundle ordinary bodies");
 const table=Object.fromEntries(files.map(f=>[f.path,f.pin]));
 const evidence=files.filter(f=>!f.path.startsWith("source/")).map(f=>({bundle_path:f.path,path:ids.evidence_prefix+"/"+f.path.replaceAll("/","__"),sha256:f.pin.sha256,bytes:f.pin.bytes}));
 const actual=cp(b.STAGING.actual_metadata).map(f=>({...f,path:ids.evidence_prefix+"/actual_input__"+f.filename}));
 const counts=cp(b.EXPECTED_COUNTS);counts.printed_endpoints=2;counts.new_endpoints=2;
 const scope=cp(b.EXPECTED_SCOPE);scope.printed_endpoints=2;scope.endpoint_counts=[2];scope.per_source_dependency_counts={[ids.module]:104};
 const stage=cp(load(N+"baseline_proof_plan").sixth03_carry624_staging);
 stage.actual_metadata=actual;stage.endpoint_counts=[2];
 stage.current_source_review={path:"reviews/FIFTH_SOURCE_PEER.json",...P.source_review};
 stage.current_source_checks={path:"reviews/FIFTH_SOURCE_CHECKS.json",...P.source_checks};
 const plan=cp(load(N+"baseline_proof_plan"));
 plan.branch=ids.local_branch;plan.target_order=[ids.module];plan.modules={[ids.module]:load(N+"target_binding")};
 plan.target_counts=counts;plan.scope=scope;
 plan.evidence=load(N+"original_localcolumns_plan").evidence.concat(evidence.map(f=>({path:f.path,sha256:f.sha256,bytes:f.bytes})),actual.map(f=>({path:f.path,sha256:f.sha256,bytes:f.bytes})));
 delete plan.sixth03_carry624_staging;plan[ids.staging_key]=stage;
 const planText=text(plan), planPin=G.textPin(planText);
 files.push({path:"proof_plan.json",pin:planPin,text:planText});
 const bindings=files.map(f=>({path:"bundle/"+f.path,sha256:f.pin.sha256,bytes:f.pin.bytes}));
 const stat=cp(load(N+"baseline_static"));stat.schema=ids.static_schema;stat.input_checkpoint_prefix=ids.CP;stat.bundle_files=bindings;stat.bundle_file_count=files.length;stat.bundle_bytes=files.reduce((s,f)=>s+f.pin.bytes,0);
 const staticText=text(stat), staticPin=G.textPin(staticText);
 const staging=cp(b.STAGING);
 staging.input_checkpoint_prefix=ids.CP;staging.static_inputs={path:ids.CI+"/STATIC_FILES.json",sha256:staticPin.sha256,bytes:staticPin.bytes};
 staging.source_branch=ids.local_branch;staging.source_plan_path=ids.new_plan;
 staging.proof_plan={path:ids.CP+"/bundle/proof_plan.json",sha256:planPin.sha256,bytes:planPin.bytes};
 staging.evidence_copies=evidence;staging.actual_metadata=actual;
 staging.printed_endpoints=2;staging.source_modules=[ids.module];staging.target_order=[ids.module];staging.endpoint_counts=[2];staging.per_source_project_dependency_counts={[ids.module]:104};
 const remap={closed_source_descriptor:"specification/FIFTH_TARGET_DESCRIPTOR.json",source_packet:"history/FIFTH_SOURCE_PACKET.json",source_api:"history/FIFTH_SOURCE_API.json",source_inverse:"history/FIFTH_SOURCE_INVERSE.json",source_review:"reviews/FIFTH_SOURCE_PEER.json",source_checks:"reviews/FIFTH_SOURCE_CHECKS.json"};
 for(const[k,path]of Object.entries(remap))staging[k]={path,...table[path]};
 staging.source_custody={path:"reviews/FIFTH_SOURCE_CUSTODY.json",...P.source_custody};
 return {descriptor:desc,descriptor_text:text(desc),descriptor_pin:G.textPin(text(desc)),proof_plan:plan,proof_plan_text:planText,proof_plan_pin:planPin,static:stat,static_text:staticText,static_pin:staticPin,bundle_files:files,bundle_bindings:bindings,staging,target_counts:counts,scope};
}
