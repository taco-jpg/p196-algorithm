function buildSeamPreparationData(X,G){
 const cp=v=>JSON.parse(JSON.stringify(v)),j=k=>X[k].json,pin=k=>X[k].pin,c=j("config"),fmt=v=>JSON.stringify(v,null,2)+"\n";
 const C=cp(X.repair_constants.values),oldC=cp(C),parts=j("parts_manifest"),archive={bytes:parts.original_member_bytes,sha256:parts.original_member_sha256};
 const roles=[
 ["source_seam","source/P196/NeutralNineCap/EightBulkPhaseSevenLeftCropSeam.lean"],
 ["source_heads","source/P196/NeutralNineCap/EightBulkPhaseSevenSeamHeadRestrictions.lean"],
 ["source_packet","history/CURRENT_SOURCE_PAIR_PACKET.json"],["source_api","specification/CURRENT_SOURCE_PAIR_API.json"],
 ["source_dependencies","dependencies/SOURCE_PAIR_DEPENDENCIES.json"],["source_review","reviews/CURRENT_PAIR_ROOT_REVIEW.json"],
 ["source_review_checks","reviews/CURRENT_PAIR_ROOT_CHECKS.json"],["source_author_manifest","reviews/SOURCE_AUTHOR_MANIFEST.json"],
 ["source_author_custody","reviews/SOURCE_AUTHOR_CUSTODY.json"],["source_inverse","history/EXACT_SOURCE_PAIR_INVERSES.json"],
 ["source_supplier_attachment","specification/COMPLETE_SUPPLIER_ATTACHMENT.json"],["source_descriptor","history/HISTORICAL_SOURCE_DESCRIPTOR.json"],
 ["actual_left_admission","reviews/ACTUAL_LEFT624_ROOT_ADMISSION.json"],["accepted_left_root","reviews/LEFT_NATIVE_ACCEPTANCE.json"],
 ["required101","dependencies/CURRENT_REQUIRED101.json"],["parent623_map","dependencies/ORIGINAL_CROP623_MODULES.json"],
 ["contract","component/CURRENT_INPUT_CONTRACT.json"],["descriptor","specification/SEAM_HEADS_TARGET_DESCRIPTOR.json"]
 ];
 const roleKeys={source_seam:"seam_source",source_heads:"heads_source",source_supplier_attachment:"supplier_attachment",
 source_descriptor:"historical_source_descriptor",actual_left_admission:"root_admission",accepted_left_root:"left_root",
 required101:"complete101_binding",parent623_map:"parent623_authority",contract:"input_bindings",descriptor:"closed_source_descriptor"};
 let assembler=X.baseline_assembler.text;const assemblerGroups=[];
 function rep(label,a,b,n=1){let at=0,offsets=[];while((at=assembler.indexOf(a,at))!==-1){offsets.push(at);at+=a.length;}
  if(offsets.length!==n)throw Error("Assembler "+label+" count "+offsets.length);
  assemblerGroups.push({label,before:a,after:b,occurrences:n,offsets_before_utf16:offsets});assembler=assembler.split(a).join(b);}
 rep("archive SHA",`ZIP_SHA='${oldC.DELTA_ZIP.sha256}'`,`ZIP_SHA='${archive.sha256}'`);
 rep("archive bytes",`ZIP_BYTES=${oldC.DELTA_ZIP.bytes}`,`ZIP_BYTES=${archive.bytes}`);
 const oldWhole=X.baseline_assembler.text.match(/^ZIP_GIT_BLOB='([^']+)'$/m)[1];
 rep("whole member identity only",`ZIP_GIT_BLOB='${oldWhole}'`,`ZIP_GIT_BLOB='${parts.original_member_git_blob_sha}'`);
 rep("parts manifest SHA",`MANIFEST_SHA='${oldC.ARTIFACTS.delta.parts_manifest.sha256}'`,`MANIFEST_SHA='${pin("parts_manifest").sha256}'`);
 rep("parts manifest bytes",`MANIFEST_BYTES=${oldC.ARTIFACTS.delta.parts_manifest.bytes}`,`MANIFEST_BYTES=${pin("parts_manifest").bytes}`);
 const partsDir=parts.parts[0].path.slice(0,parts.parts[0].path.lastIndexOf("/"));
 const oldParts=oldC.ARTIFACTS.delta.parts_manifest.path.slice(0,-"/PARTS.json".length);
 rep("parts directory",`PARTS_DIR='${oldParts}'`,`PARTS_DIR='${partsDir}'`);
 rep("archive local destination",`ARCHIVE_REL='${oldC.ARTIFACTS.delta.logical_archive_path}'`,`ARCHIVE_REL='${parts.original_member_path}'`);
 rep("original artifact ID","m['artifact_id']==18011861910",`m['artifact_id']==${parts.artifact_id}`);
 rep("CRC32","m['original_crc32']==2306675389",`m['original_crc32']==${parts.original_crc32}`);
 rep("fixed part count","len(m['parts'])==67","len(m['parts'])==66");
 rep("receipt part count","original_parts=67","original_parts=66");
 const assemblerPin=G.textPin(assembler);
 const input=j("contract").input,required=Object.keys(j("required101").records).sort();
 const controls=cp(C.SOURCE_CONTROL_BINDINGS);
 for(const b of controls){b.control_path=b.control_path.replace(oldC.C11,c.CI);b.role=b.role.replace("foundation624","left624");}
 const targets=Object.fromEntries(j("descriptor").targets.map(t=>[t.module,Object.fromEntries(["module","path","sha256","bytes","imports","endpoints","classification","definition_only","options","new_mathematical_credit"].map(k=>[k,t[k]]))]));
 const edge=[{module:c.target_order[1],imports:[c.target_order[0]]}];
 const counts={modules:2,restoration_modules:0,new_proof_modules:2,literal_data_modules:0,printed_endpoints:6,restored_endpoints:0,new_endpoints:6};
 const scope=cp(C.EXPECTED_SCOPE);for(const k of ["accepted_Foundation_dependency_count","requires_accepted_Foundation","actual_foundation624_bound"])delete scope[k];
 Object.assign(scope,{printed_endpoints:6,endpoint_counts:[3,3],accepted_dependency_count:101,
 per_source_dependency_counts:Object.fromEntries(c.target_order.map(n=>[n,101])),same_cohort_imports:edge,
 accepted_Crop_dependency_count:0,requires_accepted_Crop:false,preserved_Crop_context_only:true,
 accepted_LEFT_dependency_count:1,requires_accepted_LEFT:true,actual_left624_bound:true});
 const evidence=roles.filter(([key])=>!key.startsWith("source_")||!["source_seam","source_heads"].includes(key)).map(([key,path])=>({
 bundle_path:path,path:c.evidence_prefix+"/"+path.replaceAll("/","__"),sha256:pin(key).sha256,bytes:pin(key).bytes}));
 const actual_metadata=[["actual_input_plan","source_pins.json"],["actual_input_receipt","intake_receipt.json"],["actual_input_map","modules.json"]]
 .map(([key,filename])=>({filename,path:c.evidence_prefix+"/actual_input__"+filename,sha256:pin(key).sha256,bytes:pin(key).bytes}));
 const roleBindings=Object.fromEntries(roles.map(([key,path])=>[roleKeys[key]||key,{path,...pin(key)}]));
 const plan=cp(j("original_source_plan"));
 Object.assign(plan,{status:"SOURCE_READY_NOT_RUN",branch:c.local_branch,proposal_parent_commit:C.SOURCE,
 target_order:c.target_order,modules:targets,target_counts:counts,scope,native_input:input,
 intake_path:C.INPUT_VALIDATOR_PATH,intake_sha256:C.INPUT_VALIDATOR_SHA,
 actual_intake_control:{status:C.INTAKE_STATUS,pairs:624,intake_source_sha256:C.INPUT_VALIDATOR_SHA,
   source_plan_sha256:input.source_plan_sha256,intake_receipt_sha256:input.intake_receipt_sha256,modules_sha256:input.modules_sha256,
   compiler_calls:0,checker_calls:0,graph_queries:0},
 source_restoration_policy:{reused_input_pairs:624,current_restoration_target_count:0,
   all_six_prior_restorations_now_actual_accepted:true,all_six_restored_objects_match_original_sha256:true,
   original_receipts_rebound:false,no_accepted_pair_recompiled_or_replayed:true,
   no_union_with_Core624_Carry624_Foundation624_Tail623_Native9625_or_other_input:true,
   accepted_Crop_never_target:true,distinct_LEFT624_only:true,accepted_LEFT_never_target:true},
 evidence:[...plan.evidence,...evidence.map(({path,sha256,bytes})=>({path,sha256,bytes})),...actual_metadata.map(({path,sha256,bytes})=>({path,sha256,bytes}))],
 support_files:[...plan.support_files,...controls.map(({path,sha256,bytes})=>({path,sha256,bytes}))],
 historical_required_result_intake:cp(plan.required_result_intake),
 historical_Crop_native_required_result_intake:cp(j("repair_proof_plan").historical_Crop_native_required_result_intake),
 required_result_intake:cp(C.NATIVE_RESULT_INTAKE)});
 plan[c.staging_key]={status:"SOURCE_ONLY_REVIEWED_UNCOMPILED_ACTUAL_LEFT624_BOUND",
 original_source_commit:C.SOURCE,original_source_tree:C.SOURCE_TREE,original_source_plan_sha256:C.SOURCE_PLAN_SHA,
 accepted_dependency_modules_sha256:input.modules_sha256,accepted_dependency_count:101,accepted_dependency_names:required,
 original_dependency_count:100,accepted_crop_count:0,accepted_LEFT_count:1,actual_metadata,pending_external_source_dependencies:[],
 same_cohort_imports:edge,endpoint_counts:[3,3],source_control_installations:controls,
 all101_required_imports_must_equal_actual_restored_map:true,no_accepted_proof_repetition:true,all_public_types_preserved:true,
 current_source_review:roleBindings.source_review,current_source_API:roleBindings.source_api,actual_input_admission:roleBindings.root_admission};
 const planText=fmt(plan),planPin=G.textPin(planText);
 const bundle=roles.map(([role,path])=>({role,path:"bundle/"+path,pin:pin(role)}));
 bundle.push({role:"proof_plan",path:"bundle/proof_plan.json",pin:planPin});
 const bundleBindings=bundle.map(({path,pin})=>({path,sha256:pin.sha256,bytes:pin.bytes}));
 const staticData=cp(j("repair_static"));Object.assign(staticData,{schema:"e8-seam-heads-left624-hosted-static-input-files-v1",
 input_checkpoint_prefix:c.CP,bundle_file_count:bundle.length,bundle_bytes:bundle.reduce((s,r)=>s+r.pin.bytes,0),bundle_files:bundleBindings});
 const staticText=fmt(staticData),staticPin=G.textPin(staticText);
 const stage={
 input_checkpoint_prefix:c.CP,static_inputs:{path:c.CI+"/STATIC_FILES.json",sha256:staticPin.sha256,bytes:staticPin.bytes},
 source_branch:c.local_branch,source_plan_path:c.new_plan,
 proof_plan:{path:c.CP+"/bundle/proof_plan.json",sha256:planPin.sha256,bytes:planPin.bytes},evidence_copies:evidence,actual_metadata,
 required_project_dependency_count:101,required_project_dependency_names:required,
 accepted_parent_module:C.STAGING.accepted_parent_module,accepted_parent_source_sha256:C.STAGING.accepted_parent_source_sha256,
 accepted_LEFT_module:c.accepted_left,accepted_LEFT_input_only:true,context_only_Crop_module:c.context_only_crop,
 target_count:2,printed_endpoints:6,original_bundle_members:bundle.length,fresh_data_write_count:bundle.length+3,fresh_write_count:bundle.length+3+controls.length,
 original_intake_main_invocations:0,tools_tree:C.TOOLS_TREE,maintenance_tests:C.STAGING.maintenance_tests,
 source_modules:c.target_order,target_order:c.target_order,endpoint_counts:[3,3],same_cohort_imports:edge,
 same_batch_predecessors_require_successful_strict_gates:true,per_source_project_dependency_counts:Object.fromEntries(c.target_order.map(n=>[n,101])),
 source_control_bindings:controls,native_result_intake:C.NATIVE_RESULT_INTAKE,...roleBindings};
 Object.assign(C,{BRANCH:c.branch,WORKFLOW:c.workflow,SCHEMA:"e8-seam-heads-left624-source-prepare-plan-v1",
 INTAKE_PLAN_SHA:pin("actual_input_plan").sha256,DELTA_ZIP:archive,RESULT_ZIP:j("actual_input_plan").transport_artifact,
 DELTA_MANIFEST:j("pack_receipt").delta_manifest_sha256,
 MASTER:j("actual_input_plan").transport_artifact.execution_sha256,
 GATE_MANIFEST:j("actual_input_plan").transport_artifact.gate_manifest_sha256,
 NATIVE_CONTEXT:j("actual_input_plan").transport_artifact.native_context_sha256,
 C11:c.CI,ACCEPTED:input,STATIC_INPUTS:stage.static_inputs,INPUT_CHECKPOINT:c.CP,
 STAGING:stage,BUNDLE_BINDINGS:bundleBindings,NEW_PLAN:c.new_plan,EVIDENCE_PREFIX:c.evidence_prefix,
 LOCAL_BRANCH:c.local_branch,COHORT_ID:c.cohort,TARGET_ORDER:c.target_order,TARGET_BINDINGS:targets,
 EXPECTED_COUNTS:counts,EXPECTED_SCOPE:scope,INPUT_PLAN_VALUE:j("actual_input_plan"),SOURCE_CONTROL_BINDINGS:controls});
 C.RESULT_ZIP={bytes:j("actual_input_plan").transport_artifact.bytes,sha256:j("actual_input_plan").transport_artifact.sha256};
 C.HELPERS.delta_parts={path:c.CI+"/reassemble_left624.py",sha256:assemblerPin.sha256,bytes:assemblerPin.bytes};
 C.HELPERS.delta_content={path:c.CI+"/restore_left624.py",sha256:pin("restore_helper").sha256,bytes:pin("restore_helper").bytes};
 C.ARTIFACTS.delta={archive,manifest_sha256:C.DELTA_MANIFEST,parts_manifest:{path:partsDir+"/PARTS.json",sha256:pin("parts_manifest").sha256,bytes:pin("parts_manifest").bytes},logical_archive_path:parts.original_member_path};
 C.ORIGINAL_INTAKE.plan={path:c.CI+"/fixed_input/LEFT624_SOURCE_PINS.json",sha256:pin("actual_input_plan").sha256,bytes:pin("actual_input_plan").bytes};
 return{assembler,assemblerPin,assemblerGroups,roles,bundle,proof_plan:plan,proof_plan_text:planText,proof_plan_pin:planPin,
 static:staticData,static_text:staticText,static_pin:staticPin,constants:C};
}
