function applyRegions(original, groups) {
 let text=original;const out=[];
 for (const [name,before,after] of groups) {
  if(!before||before===after)throw Error("Empty or unchanged region "+name);
  const offsets=[];for(let i=0;(i=text.indexOf(before,i))>=0;i+=before.length)offsets.push(i);
  if(!offsets.length)throw Error("Missing region "+name);
  const prior=pin(text),afterOffsets=offsets.map((o,i)=>o+i*(after.length-before.length));
  for(let i=offsets.length-1;i>=0;i--)text=text.slice(0,offsets[i])+after+text.slice(offsets[i]+before.length);
  out.push({name,before,after,occurrences:offsets.length,before_offsets_utf16:offsets,after_offsets_utf16:afterOffsets,input:prior,output:pin(text)});
 }
 let back=text;
 for(const g of out.slice().reverse()){
  for(const at of g.after_offsets_utf16.slice().reverse()){
   if(back.slice(at,at+g.after.length)!==g.after)throw Error("Inverse region "+g.name);
   back=back.slice(0,at)+g.before+back.slice(at+g.after.length);
  }
  if(JSON.stringify(pin(back))!==JSON.stringify(g.input))throw Error("Intermediate inverse "+g.name);
 }
 if(back!==original)throw Error("Complete inverse mismatch");
 return {text,groups:out,baseline:pin(original),derived:pin(text),forward_byte_exact:true,inverse_byte_exact:true};
}

function prettyPython(value) {
 const s=JSON.stringify(value,null,4);let out="",quote=false,esc=false;
 for(let i=0;i<s.length;){const c=s[i];if(quote){out+=c;i++;if(esc)esc=false;else if(c==="\\")esc=true;else if(c==='"')quote=false;}
 else if(c==='"'){quote=true;out+=c;i++;}
 else {const m=s.slice(i).match(/^(true|false|null)\b/);if(m){out+=({true:"True",false:"False",null:"None"})[m[1]];i+=m[1].length;}else {out+=c;i++;}}}
 return out;
}

function assembleInputs() {
 const P="d4next028736prep:",S="d4next028736source:",pin=eval(load("second03recover:pin_source"));
 const cp=load(P+"config"),old=load(P+"baseline_constants").values,clone=x=>JSON.parse(JSON.stringify(x)),pick=x=>({git_blob:x.git_blob,sha256:x.sha256,bytes:x.bytes});
 const peer=load(P+"source_peer"),checks=load(P+"source_peer_checks");
 if (!peer?.value || !checks?.value) throw Error("Genuine source peer and checks are required");
 const packet=load(S+"packet"),dep=load(S+"dependencies").value,files=packet.value.source_files;
 const originals=load(S+"selected_original_sources").map(x=>({module:x.module,range:x.range,pin:x.pin,public_header_and_footer_exact:true}));
 const types=load(S+"API").value.public_types.map(x=>({module:x.module,endpoint:x.endpoint,type:x.expanded_public_type}));
 const evidenceAssets=clone(load(P+"bundle_fixed_assets")).concat([
   {name:"source_peer",bundle_path:"reviews/source_review.spatial_cap_search.json",...pick(peer),body_store:P+"source_peer"},
   {name:"source_peer_checks",bundle_path:"reviews/static_checks.spatial_cap_search.json",...pick(checks),body_store:P+"source_peer_checks"}]);
 const evidenceCopies=evidenceAssets.map(x=>({bundle_path:x.bundle_path,path:cp.evidence_prefix+"/"+x.bundle_path.replaceAll("/","__"),sha256:x.sha256,bytes:x.bytes}));
 const st=clone(old.STAGING);
 st.input_checkpoint_prefix=cp.checkpoint;st.source_branch=cp.source_branch;st.source_plan_path=cp.source_plan_path;
 st.source_modules=Object.fromEntries(dep.targets.map(x=>[x.module,x]));st.source_files=files;st.target_order=dep.target_order;
 st.evidence_copies=evidenceCopies;
 st.actual_metadata=old.STAGING.actual_metadata.map(x=>({...x,path:x.path.replace("d4_next028224_split32_from646_v1","d4_next028736_split32_from646_v1")}));
 st.required_project_dependency_names=dep.required_accepted_modules;
 st.original203_binding={path:"original_source_packet/DEPENDENCIES.json",...pick(load(S+"dependencies"))};
 st.source_packet={path:"original_source_packet/SOURCE_PACKET.json",...pick(packet)};
 st.source_contract={path:"original_source_packet/CONTRACT.json",...pick(load(S+"contract"))};
 st.source_peer={path:"reviews/source_review.spatial_cap_search.json",...pick(peer),status:peer.value.status};
 st.source_peer_checks={path:"reviews/static_checks.spatial_cap_search.json",...pick(checks)};
 st.repair_candidate=clone(load(S+"candidate"));st.same_cohort_edges=dep.same_cohort_edges;
 st.original_unattempted_four=originals;st.exact_public_statements=types;
 st.original_bundle_members=20+1+evidenceAssets.length;
 const stage=clone(old.STAGING.source_stage);
 stage.repair_candidate=st.repair_candidate;stage.source_files=files;stage.source_packet=st.source_packet;stage.source_peer=st.source_peer;stage.source_peer_checks=st.source_peer_checks;
 stage.accepted_dependency_names=st.required_project_dependency_names;stage.original203_binding=st.original203_binding;
 stage.actual_metadata=st.actual_metadata;stage.same_cohort_edges=st.same_cohort_edges;
 stage.unique_interval=[28736,29248];stage.original_unattempted_four_preserved=originals;
 delete stage.unselected253_not_scheduled;stage.unselected249_not_scheduled=true;
 delete stage.prior_accepted135_not_scheduled;stage.prior_accepted155_not_scheduled=true;
 stage.prior_accepted_unique_indices=48192;stage.prior4_of_original257_now_accepted_not_scheduled=true;
 delete stage.actual651_or676_created;stage.actual651_or666_or676_created=false;
 st.source_stage=stage;
 const plan=clone(load(P+"baseline_proof_plan").value);
 plan.branch=cp.source_branch;plan.target_order=st.target_order;plan.modules=st.source_modules;
 plan.scope=clone(load(P+"new_scope"));
 plan.evidence=plan.evidence.slice(0,465).concat([...evidenceCopies,...st.actual_metadata].map(({path,sha256,bytes})=>({path,sha256,bytes})));
 delete plan.d4_next028224_split32_staging;plan.d4_next028736_split32_staging=stage;
 const save=(name,value)=>{const text=JSON.stringify(value,null,2)+"\n";const x={text,value,...pin(text)};store(P+name,x);return x;};
 const proof=save("proof_plan",plan);
 st.proof_plan={path:cp.checkpoint+"/bundle/proof_plan.json",sha256:proof.sha256,bytes:proof.bytes};
 const bundleAssets=evidenceAssets.concat(files.map(x=>({name:"target:"+x.module,bundle_path:"source/"+x.module.replaceAll(".","/")+".lean",...pick(x),body_store:S+"source:"+x.module})),
   [{name:"proof_plan",bundle_path:"proof_plan.json",...pick(proof),body_store:P+"proof_plan"}]);
 const bundleBindings=bundleAssets.map(x=>({path:"bundle/"+x.bundle_path,sha256:x.sha256,bytes:x.bytes}));
 const stat=clone(load(P+"baseline_static").value);
 stat.schema="e8-d4-next028736-split32-hosted-static-input-files-v1";stat.input_checkpoint_prefix=cp.checkpoint;stat.bundle_files=bundleBindings;
 stat.bundle_file_count=bundleAssets.length;stat.bundle_bytes=bundleAssets.reduce((a,x)=>a+x.bytes,0);
 const staticFile=save("static",stat);
 st.static_inputs={path:cp.control_prefix+"/STATIC_FILES.json",sha256:staticFile.sha256,bytes:staticFile.bytes};
 store(P+"new_staging",st);store(P+"bundle_assets",bundleAssets);store(P+"evidence_assets",evidenceAssets);store(P+"new_bundle_bindings",bundleBindings);
 store(P+"expected_counts",{bundle:bundleAssets.length,evidence:evidenceAssets.length,actual_metadata:3,new_writes:bundleAssets.length+3,proof_evidence:plan.evidence.length,targets:20,endpoints:20,imports:203,pairs:646});
 return {proof:pick(proof),static:pick(staticFile),counts:load(P+"expected_counts")};
}

function assembleControls() {
 const P="d4next028736prep:",S="d4next028736source:",pin=eval(load("second03recover:pin_source"));
 const apply=eval("("+load(P+"apply_regions_source")+")"),pretty=eval("("+load(P+"pretty_python_literal_source")+")");
 const cp=load(P+"config"),old=load(P+"baseline_constants").values,st=load(P+"new_staging"),counts=load(P+"expected_counts");
 if (!st || !load(P+"peer_guard_block"))throw Error("Closed exact inputs and genuine peer guard required");
 const vals={BRANCH:cp.branch,WORKFLOW:cp.workflow,SCHEMA:"e8-d4-next028736-split32-hosted-source-prepare-plan-v1",
 C11:cp.control_prefix,STATIC_INPUTS:st.static_inputs,INPUT_CHECKPOINT:cp.checkpoint,STAGING:st,
 BUNDLE_BINDINGS:load(P+"new_bundle_bindings"),NEW_PLAN:cp.source_plan_path,EVIDENCE_PREFIX:cp.evidence_prefix,
 LOCAL_BRANCH:cp.source_branch,COHORT_ID:cp.cohort_id,TARGET_ORDER:st.target_order,TARGET_BINDINGS:st.source_modules,
 EXPECTED_SCOPE:load(P+"new_scope")};
 const groups=Object.entries(vals).map(([k,v])=>["complete_column_zero_"+k,load(P+"baseline_constant_blocks")[k],k+" = "+pretty(v)+"\n"]);
 const functions=load(P+"baseline_functions"),changed=[];
 for(const fn of functions){
  let t=fn.text;
  if(fn.name==="validate_split32_plan"){
   const reviewStart=t.indexOf('    review = read_json(regular(bundle, STAGING["source_peer"]["path"]))');
   const packetStart=t.indexOf('    packet = read_json(regular(bundle, STAGING["source_packet"]["path"]))');
   if(reviewStart<0||packetStart<reviewStart)throw Error("Peer region anchors");
   t=t.slice(0,reviewStart)+load(P+"peer_guard_block")+t.slice(packetStart);
   const cStart=t.indexOf('    contract = read_json(regular(bundle, STAGING["source_contract"]["path"]))');
   const aStart=t.indexOf('    accepted = read_json(regular(c["root"], "accepted646/intake/modules.json"))');
   if(cStart<0||aStart<cStart)throw Error("Contract region anchors");
   t=t.slice(0,cStart)+load(P+"validator_contract_block")+t.slice(aStart);
   t=t.replace('"start": 28224, "end_exclusive": 28736','"start": 28736, "end_exclusive": 29248');
   t=t.replace('closure["status"] == "EXACT203_ORIGINAL646_RECORDS_SOURCE_ONLY"','closure["status"] == "SOURCE_ONLY_UNCOMPILED"');
   t=t.replace('closure["actual651_or676_created"] is False','closure["actual651_or666_or676_created"] is False and\n         closure["canonical_input_created"] is False');
  }
  if(fn.name==="validate_static")t=t.replace('== 69 and','== '+counts.bundle+' and');
  if(fn.name==="build_actual_specification")t=t.replace("Exact sixty-nine-input copy readback differs","Exact "+counts.bundle+"-input copy readback differs");
  if(fn.name==="prepare")t=t.replace('== 72, "Exact fresh write scope differs"','== '+counts.new_writes+', "Exact fresh write scope differs"');
  t=t.replaceAll("next028224","next028736");
  if(t!==fn.text){groups.push(["complete_function_"+fn.name,fn.text,t]);changed.push(fn.name);}
 }
 const derivation=apply(load(P+"baseline_driver").text,groups),driver={text:derivation.text,...pin(derivation.text)};
 store(P+"driver",driver);store(P+"driver_inverses",derivation);store(P+"changed_functions",changed);store(P+"constant_values_changed",vals);
 const outer=JSON.parse(JSON.stringify(load(P+"baseline_outer_plan").value));
 outer.schema=vals.SCHEMA;outer.branch=cp.branch;outer.workflow_path=cp.workflow;outer.staging=st;
 outer.runner={path:cp.control_prefix+"/hosted_next028736_split32_prepare.py",sha256:driver.sha256,bytes:driver.bytes};
 const outerText=JSON.stringify(outer,null,2)+"\n",outerFile={value:outer,text:outerText,...pin(outerText)};store(P+"outer_plan",outerFile);
 const bundle=load(P+"bundle_assets"),maintenance=load(P+"maintenance_bindings");
 const sparse=[cp.workflow,outer.runner.path,cp.control_prefix+"/plan.json",cp.control_prefix+"/STATIC_FILES.json",
   ...maintenance.map(x=>cp.control_prefix+"/"+x.path),...bundle.map(x=>cp.checkpoint+"/bundle/"+x.bundle_path),
   ...load(P+"inherited_sparse_paths")];
 if(new Set(sparse).size!==sparse.length)throw Error("Sparse duplicates");
 const oldWF=load(P+"baseline_workflow").text,oldSparse=load(P+"baseline_sparse_block"),newSparse=sparse.map(x=>"            "+x+"\n").join("");
 const oldFallback=old.TARGET_ORDER.map(n=>"            "+'\u0024{{ github.workspace }}'+"/"+cp.source_checkout+"/"+old.TARGET_BINDINGS[n].path+"\n").join("");
 const newFallback=st.target_order.map(n=>"            "+'\u0024{{ github.workspace }}'+"/"+cp.source_checkout+"/"+st.source_modules[n].path+"\n").join("");
 const wfGroups=[["complete_first_sparse_scope",oldSparse,newSparse],["complete_uncompiled_fallback20",oldFallback,newFallback],
 ["fixed_cohort_identity","next028224","next028736"],
 ["fresh_first_attempt_branch_workflow","e8-d4-next028736-split32-source-prepare02","e8-d4-next028736-split32-source-prepare01"],
 ["complete_outer_plan_hash",load(P+"baseline_outer_plan").sha256,outerFile.sha256]];
 const wfDerivation=apply(oldWF,wfGroups);
 const workflow={text:wfDerivation.text,...pin(wfDerivation.text)};
 store(P+"workflow",workflow);store(P+"workflow_inverses",wfDerivation);store(P+"sparse_paths",sparse);
 return {driver:pin(driver.text),outer_plan:pin(outerText),workflow:pin(workflow.text),driver_groups:groups.length,
   changed_functions:changed,unchanged_function_count:functions.length-changed.length,wf_groups:wfGroups.length,sparse_count:sparse.length};
}

function jsonInverse(before,after) {
 const a=JSON.parse(before),b=JSON.parse(after),keys=[...new Set([...Object.keys(a),...Object.keys(b)])],groups=[];
 for(const key of keys)if(JSON.stringify(a[key])!==JSON.stringify(b[key])||Object.hasOwn(a,key)!==Object.hasOwn(b,key))
  groups.push({key,before_present:Object.hasOwn(a,key),after_present:Object.hasOwn(b,key),before:a[key]??null,after:b[key]??null});
 const apply=(initial,forward)=>{const x=JSON.parse(JSON.stringify(initial));for(const g of groups){const present=forward?g.after_present:g.before_present,value=forward?g.after:g.before;if(present)x[g.key]=JSON.parse(JSON.stringify(value));else delete x[g.key];}
 const ordered={};for(const key of forward?Object.keys(b):Object.keys(a))ordered[key]=x[key];return JSON.stringify(ordered,null,2)+"\n";};
 if(apply(a,true)!==after||apply(b,false)!==before)throw Error("Whole JSON byte inverse");
 return {baseline:pin(before),derived:pin(after),groups,original_top_key_order:Object.keys(a),derived_top_key_order:Object.keys(b),forward_byte_exact:true,inverse_byte_exact:true};
}

const genuinePeerGuardText = "    review = read_json(regular(bundle, STAGING[\"source_peer\"][\"path\"]))\n    need(review[\"schema\"] == \"e8-d4-next028736-split32-independent-source-review-v1\" and\n         review[\"status\"] == \"PASS_SOURCE_API_AND_CUSTODY_REVIEW_ONLY_UNCOMPILED\" and\n         review[\"reviewer\"] == \"spatial_cap_search\" and\n         review[\"subject\"][\"candidate\"] == STAGING[\"repair_candidate\"][\"commit\"] and\n         review[\"subject\"][\"tree\"] == STAGING[\"repair_candidate\"][\"tree\"] and\n         review[\"subject\"][\"parent\"] == STAGING[\"repair_candidate\"][\"parent\"] and\n         review[\"subject\"][\"source_packet\"] == review[\"source_packet\"] ==\n             {key: STAGING[\"source_packet\"][key] for key in (\"git_blob\", \"sha256\", \"bytes\")} and\n         review[\"source_files\"] == STAGING[\"source_files\"] and\n         len(review[\"source_files\"]) == 20 and sum(item[\"bytes\"] for item in review[\"source_files\"]) == 26844 and\n         review[\"scope\"] == {\"start\": 28736, \"end_exclusive\": 29248, \"unique_indices\": 512,\n             \"original128_sources\": 4, \"new32_children\": 16, \"new128_facades\": 4,\n             \"modules\": 20, \"endpoints\": 20, \"private_decisions\": 16, \"typed_joins\": 12,\n             \"external_imports\": 203, \"actual_input_pairs\": 646} and\n         review[\"dependencies\"][\"descriptor\"] ==\n             {key: STAGING[\"original203_binding\"][key] for key in (\"git_blob\", \"sha256\", \"bytes\")} and\n         review[\"dependencies\"][\"actual_input\"] == dict(ACCEPTED, publication=STAGING[\"actual_input_publication\"]) and\n         review[\"dependencies\"][\"records_checked\"] == 203 and\n         all(review[\"dependencies\"][key] is True for key in\n             (\"complete_records_equal_to_actual646\", \"complete_records_equal_to_previous_accepted_descriptor\",\n              \"recursive_closure_exact\", \"all_internal_imports_earlier\")) and\n         review[\"dependencies\"][\"same_cohort_edges\"] == 16 and\n         review[\"inverse_groups\"] == {\"child\": 48, \"facade\": 28, \"original_facade\": 16,\n                                       \"all_complete_forward_and_reverse\": True} and\n         review[\"original_history\"][\"prior_accepted128\"] == 4 and\n         review[\"original_history\"][\"selected_original128\"] == 4 and\n         review[\"original_history\"][\"other_original_unstarted\"] == 249 and\n         review[\"blockers\"] == [] and review[\"source_changes_requested\"] == [] and\n         review[\"mathematical_acceptance\"] is False and review[\"actual_new_map\"] is None and\n         review[\"checks\"] == dict(\n             {key: STAGING[\"source_peer_checks\"][key] for key in (\"git_blob\", \"sha256\", \"bytes\")},\n             schema=\"e8-d4-next028736-split32-independent-source-checks-v1\", count=1313, all_pass=True) and\n         review[\"actions\"][\"source_metadata_reads\"] is True and\n         review[\"actions\"][\"pure_text_and_hash_checks\"] is True and\n         all(type(review[\"actions\"][key]) is int and review[\"actions\"][key] == 0 for key in\n             (\"compiler\", \"project_helper\", \"source_predicate_evaluation\", \"original_Actions_API\",\n              \"original_log_or_archive_read\", \"opaque_part_or_object_read\", \"refs\", \"activation\")),\n         \"Genuine independent twenty-source review or its exact source bindings differ\")\n    review_checks = read_json(regular(bundle, STAGING[\"source_peer_checks\"][\"path\"]))\n    need(review_checks[\"schema\"] == \"e8-d4-next028736-split32-independent-source-checks-v1\" and\n         review_checks[\"status\"] == review[\"status\"] and\n         review_checks[\"subject\"] == {key: review[\"subject\"][key]\n                                      for key in (\"candidate\", \"tree\", \"parent\", \"source_packet\")} and\n         review_checks[\"check_count\"] == len(review_checks[\"checks\"]) == 1313 and\n         all(item[\"status\"] == \"PASS\" for item in review_checks[\"checks\"]) and\n         all(type(review_checks[key]) is int and review_checks[key] == 0 for key in\n             (\"original_predicate_evaluations\", \"compiler_invocations\", \"project_helper_invocations\",\n              \"original_API_calls\", \"opaque_body_reads\", \"ref_mutations\")),\n         \"The complete genuine independent source checks differ\")\n";

const fixedContractGuardText = "    contract = read_json(regular(bundle, STAGING[\"source_contract\"][\"path\"]))\n    need(contract[\"schema\"] == \"e8-d4-next028736-split32-source-contract-v1\" and\n         contract[\"status\"] == \"SOURCE_ONLY_PENDING_INDEPENDENT_REVIEW_AND_NATIVE_FREEZE\" and\n         contract[\"scope\"] == packet[\"scope\"] and contract[\"source_order\"] == TARGET_ORDER and\n         contract[\"source_bindings\"] == STAGING[\"source_files\"] and\n         contract[\"actual_input\"] == dict(ACCEPTED, publication=STAGING[\"actual_input_publication\"]) and\n         contract[\"required_external_records\"] == 203 and\n         contract[\"dependency_descriptor\"] == {key: STAGING[\"original203_binding\"][key]\n                                                for key in (\"git_blob\", \"sha256\", \"bytes\")} and\n         contract[\"accepted_template_root\"] == packet[\"accepted_root\"] and\n         all(contract[key] is True for key in\n             (\"universal_hI_required\", \"sourceCheck4_unchanged\", \"original128_interfaces_unchanged\",\n              \"accepted155_not_scheduled\", \"original257_snapshot_preserved\",\n              \"prior4_now_accepted_not_scheduled\",\n              \"selected4_original128_replaced_by_exact16plus4_derivatives\",\n              \"other249_not_scheduled\", \"excluded1024_not_scheduled\")) and\n         contract[\"required_future_guards\"] == [\n             \"Restore the exact original646 source and object records under their original provenance.\",\n             \"Require all20 new target paths absent in the restored original646 workspace; source915f absence was not independently inspected here.\",\n             \"Create16 new32 children and four original-name128 typed facades in that restored workspace. Their four original unaccepted128 proof bodies remain immutable history; no accepted or existing source file may be overwritten.\",\n             \"Reject any different or extra target, dependency, interval, public parameter, source body, or accepted-target replay.\",\n             \"Use exact closed independent source/API peer; do not treat author static checks as compiler acceptance.\"] and\n         all(contract[key] is None for key in\n             (\"source_preparation\", \"source_freeze\", \"native_controls\", \"native_run\",\n              \"objects\", \"receipt\", \"canonical_map\", \"independent_peer\", \"mathematical_acceptance\")) and\n         contract[\"full_h4\"] is False and contract[\"physical_return_exclusion\"] is False and\n         contract[\"P196_status\"] == \"UNDECIDED\",\n         \"The four original public statements, exact new scope or preservation differs\")\n";
