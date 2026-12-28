function buildHeadsNative02(x,H,G){
 const c=x.config,old=JSON.parse(x.baseline_outer),fp=JSON.parse(x.frozen_plan),ad=JSON.parse(x.actual_admission),ia=JSON.parse(x.input_admission),ip=JSON.parse(x.input_plan),parts=JSON.parse(x.parts),pack=JSON.parse(x.pack_receipt),fr=JSON.parse(x.freeze),required=JSON.parse(x.required102);
 const cp=c.checkpoint,ci=c.control_directory,oldci="research/ci/e8_seam_heads_left624_native01_v1",tag=c.branch.slice(9),oldtag="e8-hosted-seam-heads-left624-01",pairs=fp.native_input;
 const groups={wrapper:[],packer:[],assembler:[],transport:[],workflow:[],outer:[]};
 function replace(s,name,before,after,list,expected){
  const n=s.split(before).length-1;if(!before||!n||(expected!==undefined&&n!==expected)||before===after)throw Error("literal "+name+" "+n);
  const offsets=[];let at=0;for(let i=0;i<n;i++){const z=s.indexOf(before,at);offsets.push(z);at=z+before.length;}
  list.push({name,before,after,occurrences:n,offsets_utf16:offsets});return s.split(before).join(after);
 }
 const packer=replace(x.baseline_packer,"current_result_intake_10d",old.proof.intake_sha256,fp.required_result_intake.sha256,groups.packer,1),packerPin=G.textPin(packer);
 let wrapper=x.baseline_wrapper;const W=(n,a,b,k)=>{wrapper=replace(wrapper,n,a,b,groups.wrapper,k);};
 W("single_module_description",'"""Native invocation: Seam then Heads, six endpoints from exact admitted LEFT-on-Crop624; accepted modules are input only."""','"""Native invocation: Heads SOURCE02, three endpoints from exact admitted Seam625; accepted modules are input only."""',1);
 W("current_intake_10d",old.proof.intake_sha256,fp.intake_sha256,1);
 W("actual_Seam625_contract",wrapper.slice(wrapper.indexOf("CROP_INPUT = {"),wrapper.indexOf("\nTARGET_ORDER =")),"CROP_INPUT = "+JSON.stringify({pairs:pairs.pairs,source_plan_sha256:pairs.source_plan_sha256,intake_receipt_sha256:pairs.intake_receipt_sha256,modules_sha256:pairs.modules_sha256},null,4),1);
 const s=wrapper.indexOf("TARGET_ORDER = [");W("only_Heads_SOURCE02_target",wrapper.slice(s,wrapper.indexOf("\nB =",s)),"TARGET_ORDER = "+JSON.stringify(fp.target_order,null,4),1);
 W("fixed_schema",old.schema,"e8-hosted-native-fixed-seam625-heads-source02-wrapper-plan-v1",1);
 W("exact_625_pair_guard",'p["proof"]["accepted_input_pairs"] == 624','p["proof"]["accepted_input_pairs"] == 625',1);
 W("exact_single_target_guard",'p["proof"]["target_count"] == 2','p["proof"]["target_count"] == 1',1);
 W("current_input_plan_status","ORIGINAL_LEFT_PASSED_PREFIX_FROM_FAILED_NATIVE_BATCH_INPUT_PLAN",ip.status,1);
 W("matching_b190_transport",old.helpers.content_transport.sha256,x.pins.transport.sha256,1);
 W("matching_10d_result_packer",old.helpers.packer.sha256,packerPin.sha256,1);
 let assembler=x.baseline_assembler;const A=(n,a,b,k=1)=>{assembler=replace(assembler,n,a,b,groups.assembler,k);};
 const newPartsDir=parts.parts[0].path.slice(0,parts.parts[0].path.lastIndexOf("/")),newPrefix=ia.originals.prefix;
 A("exact_archive_SHA",old.intake_transport.delta_archive.sha256,parts.original_member_sha256);
 A("exact_archive_bytes","ZIP_BYTES=276737673","ZIP_BYTES="+parts.original_member_bytes);
 A("exact_uncreated_whole_metadata","4bd9a80af37902d4e2dad19d26ef547b5d71c163",parts.original_member_git_blob_sha);
 A("exact_parts_SHA",old.intake_transport.delta_parts_manifest.sha256,x.pins.parts.sha256);
 A("exact_parts_bytes","MANIFEST_BYTES=28751","MANIFEST_BYTES="+x.pins.parts.bytes);
 A("exact_parts_directory",old.intake_transport.delta_parts_manifest.path.slice(0,-11),newPartsDir);
 A("exact_logical_archive_path",old.intake_transport.delta_archive.path,parts.original_member_path);
 A("actual_original_artifact","m['artifact_id']==18014335175","m['artifact_id']=="+parts.artifact_id);
 A("actual_original_crc","m['original_crc32']==2942657104","m['original_crc32']=="+parts.original_crc32);
 A("actual_part_count","len(m['parts'])==66","len(m['parts'])=="+parts.parts.length);
 A("actual_part_count_receipt","original_parts=66","original_parts="+parts.parts.length);
 if(assembler!==x.assembler)throw Error("executed source-preparer assembler differs");
 const transport=replace(x.baseline_transport,"exact_10d_intake_global",old.proof.intake_sha256,fp.intake_sha256,groups.transport,1);
 if(transport!==x.transport)throw Error("established b190 transport differs");
 const wrapperPin=G.textPin(wrapper),assemblerPin=G.textPin(assembler),transportPin=G.textPin(transport);
 const o=JSON.parse(x.baseline_outer);
 o.schema="e8-hosted-native-fixed-seam625-heads-source02-wrapper-plan-v1";o.branch=c.branch;o.workflow_path=c.workflow;o.cohort_id=c.cohort_id;o.accepted_input=pairs;
 o.wrapper={path:ci+"/run_native.py",sha256:wrapperPin.sha256,bytes:wrapperPin.bytes};
 o.helpers.content_transport={path:ci+"/restore_seam625.py",sha256:transportPin.sha256,bytes:transportPin.bytes};
 o.helpers.delta_parts_reconstruction={path:ci+"/reassemble_seam625.py",sha256:assemblerPin.sha256,bytes:assemblerPin.bytes};
 o.helpers.packer={path:ci+"/pack_native.py",sha256:packerPin.sha256,bytes:packerPin.bytes};
 o.intake_transport.delta_archive={path:parts.original_member_path,sha256:parts.original_member_sha256,bytes:parts.original_member_bytes};
 o.intake_transport.delta_manifest_sha256=pack.delta_manifest_sha256;
 o.intake_transport.delta_parts_manifest={path:newPartsDir+"/PARTS.json",sha256:x.pins.parts.sha256,bytes:x.pins.parts.bytes};
 o.intake_transport.original_delta_pack_receipt={path:newPrefix+"/original_output/packed/PACK_RECEIPT.json",sha256:x.pins.pack_receipt.sha256,bytes:x.pins.pack_receipt.bytes};
 o.proof.accepted_input_pairs=625;o.proof.target_count=1;o.proof.target_order=fp.target_order;o.proof.endpoint_count=3;o.proof.endpoint_counts=[3];o.proof.intake_sha256=fp.intake_sha256;
 o.proof.plan_path=fr.source_plan.path;o.proof.plan_sha256=x.pins.frozen_plan.sha256;o.proof.plan_bytes=x.pins.frozen_plan.bytes;
 o.proof.source_bundle={path:ci+"/assets/heads_source02_seam625_source.bundle",sha256:ad.actual_source_bundle.sha256,bytes:ad.actual_source_bundle.bytes};
 o.proof.source_commit=fr.source_commit;o.proof.source_tree=fr.source_tree;
 const sourceInfo={...fp.modules[fp.target_order[0]],git_blob:x.pins.source.git_blob,source_status:"SOURCE02_REVIEWED_UNCOMPILED"};
 o.scope={
 P196_verdict:"UNDECIDED",new_source_frozen:true,new_targets_verified:0,new_gate_invoked:false,new_mathematical_acceptance:false,source_only_until_actual_native_gates:true,
 accepted_input_kind:ia.status,accepted_input_pairs:625,accepted_sources_recompiled:false,accepted_objects_replayed:false,all625_accepted_complete_records_reused:true,accepted_LEFT_and_Seam_are_unselected_inputs:true,Crop_context_only:true,other_distinct_input_maps_not_merged:true,
 actual_input_root_acceptance:x.pins.input_admission,actual_input_contract:pairs,actual_input_map:ia.actual.map,actual_input_intake:ia.actual.receipt,actual_input_plan:ia.actual.plan,actual_input_pack_receipt:x.pins.pack_receipt,actual_input_parts_manifest:x.pins.parts,
 current_input_validator:{...x.pins.input_validator,path:fp.intake_path},
 mandatory_adjacent_historical_validators:[
 {...x.pins.df79,path:"research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_df79_history.py"},
 {...x.pins.c458,path:"research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_c458_history.py"}],
 matching_transport:transportPin,matching_transport_executed_source_preparation:ad.producer,
 target_order:fp.target_order,endpoint_counts:[3],target_count:1,endpoint_count:3,mathematical_sources:[sourceInfo],source_options:[{module:sourceInfo.module,options:sourceInfo.options}],
 same_cohort_edges:[],required_pending_predecessors:{[fp.target_order[0]]:[]},
 accepted_dependency_count:102,original_dependency_count:100,accepted_crop_dependency_count:0,accepted_LEFT_dependency_count:1,accepted_Seam_dependency_count:1,
 required_project_dependency_names:required.topological_order,required_inventory_order:"DEPENDENCY_BEFORE_CONSUMER_TOPOLOGICAL",
 complete_required_accepted_records:{path:cp+"/input/REQUIRED_102_RECORDS.json",...x.pins.required102},
 logical_closure_including_targets:103,native_prefix:"e8-native-fixed-carry624-"+c.cohort_id+"-",native_context:null,actual_native_result:null,independent_current_control_review:null,
 actual_source_semantic_review:x.pins.actual_admission,original_freeze_receipt:x.pins.freeze,actual_source_original_receipt:ad.original_publication,
 complete_original_source_subtree:ad.original_graft,prepared_source_plan:x.pins.frozen_plan,
 source_bundle_only:{...ad.actual_source_bundle,source_commit:fr.source_commit,source_tree:fr.source_tree,remote_source_object_fetch_permitted:false,opaque_body_read_by_author:false},
 source_identity_distinctions:{historical_plan_base:fp.base_commit,LOCAL_parent:fr.parent_commit,bundle_prerequisite:fr.bundle_base,wrapper_BASE:o.proof.base_commit,no_LOCAL_remote_GET:true},
 original_preparation:{...ad.producer,own_log:"CONSUMED_FOREVER"},original_source_archives:ad.originals,both_producer_collector_ownlogs:ad.both_ownlogs,current_original_guard:x.pins.current_guard,
 current_source_genuine:x.pins.source_genuine,current_source_API:x.pins.source_API,source_staging:{changed_files:ad.actual_changed_files,staging:ad.actual_staging_review,source_validation:ad.actual_source_validation},
 historical_failed_Heads_source01:{git_blob:"9ceeae862f59d13a8aea80efc489b30e59c794f4",native_run:52231191277,native_job:161519185786,outcome:"FAILED_AFTER_PASSED_SEAM",authority:x.pins.baseline_native_outcome,source02_genuine:x.pins.source_genuine},
 result_packer_binding:{before:x.pins.baseline_packer,after:packerPin,sole_changed_global:"RESULT_INTAKE",required_result_intake:fp.required_result_intake,all20_function_bodies_unchanged:true},
 resource_limits_unchanged:true,source_helper_invocations_by_author:0,compiler_invocations_by_author:0,checker_invocations_by_author:0,original_acquisitions_by_author:0,
 executed_native_control_baseline:{...c.executed_baseline,packet:x.pins.baseline_packet,genuine:x.pins.baseline_peer,wrapper:x.pins.baseline_wrapper,outer_plan:x.pins.baseline_outer,workflow:x.pins.baseline_workflow,all_generic_gate_algorithms_retained:true},
 diagnostic_display:{source:x.pins.diagnostic,original_bytes_only:true,byte_identical_to_executed_baseline:true},dispatch:{branch:c.branch,workflow:c.workflow,attempt:1,activation_owner:"ROOT"},
 inherited_CROP_INPUT_and_fixed_carry624_internal_labels:"Historical identifiers only; exact admitted Seam625 contract and current source02 bindings govern this run.",
 runtime_source_materialization:{aliases:[
 {path:o.proof.source_bundle.path,pin:{git_blob:ad.actual_source_bundle.git_blob,sha256:ad.actual_source_bundle.sha256,bytes:ad.actual_source_bundle.bytes},origin_path:ad.actual_source_bundle.path,mode:"100644",type:"blob",opaque:true,body_read_by_author:false},
 {path:ci+"/assets/FREEZE_RECEIPT.json",pin:x.pins.freeze,origin_path:ad.original_graft.path+"/original_output/freeze/FREEZE_RECEIPT.json",mode:"100644",type:"blob",opaque:false,body_read_by_author:true}],
 original_subtree_preserved:true,all_existing_hash_and_length_checks_preserved:true,algorithm_changed:false},
 no_source_proof_replay_or_companion_targets:true,source_root_binding:x.pins.actual_admission,
 audit_qualification:"The imported audit emits exact endpoint axiom checks; complete public types are bound by source/API and strict compilation, without claiming a separate imported full-type print."
 };
 const at=(v,path)=>path.split(".").reduce((a,k)=>a?.[k],v),roots=["schema","branch","workflow_path","wrapper","accepted_input","cohort_id","scope",...Object.keys(o.helpers).map(k=>"helpers."+k),...Object.keys(o.proof).map(k=>"proof."+k),...Object.keys(o.intake_transport).map(k=>"intake_transport."+k)];
 for(const path of roots){const before=at(old,path),after=at(o,path);if(JSON.stringify(before)!==JSON.stringify(after))groups.outer.push({path,before_exists:before!==undefined,before:before??null,after});}
 const outer=JSON.stringify(o,null,2)+"\n",outerPin=G.textPin(outer);
 let workflow=x.baseline_workflow;const F=(n,a,b,k)=>{workflow=replace(workflow,n,a,b,groups.workflow,k);};
 const oldPartLines=workflow.split("\n").filter(l=>l.startsWith("            /"+old.intake_transport.delta_parts_manifest.path.slice(0,-11)+"/"));
 const newPartLines=["            /"+newPartsDir+"/PARTS.json",...parts.parts.map(p=>"            /"+p.path)];
 F("exact_76_saved_parts_and_manifest",oldPartLines.join("\n"),newPartLines.join("\n"),1);
 F("branch_workflow_artifact_and_root_namespace",oldtag,tag);
 F("new_control_directory",oldci,ci);
 F("exact_outer_plan_SHA",x.pins.baseline_outer.sha256,outerPin.sha256,1);
 F("exact_wrapper_SHA",x.pins.baseline_wrapper.sha256,wrapperPin.sha256,1);
 F("exact_wrapper_bytes","plan['wrapper']['bytes']=="+x.pins.baseline_wrapper.bytes,"plan['wrapper']['bytes']=="+wrapperPin.bytes,1);
 F("exact_packer_SHA",old.helpers.packer.sha256,packerPin.sha256,1);
 F("exact_input_parts_manifest_path",old.intake_transport.delta_parts_manifest.path,newPartsDir+"/PARTS.json",1);
 F("exact_input_archive_path",old.intake_transport.delta_archive.path,parts.original_member_path,1);
 F("exact_input_parts_SHA",old.intake_transport.delta_parts_manifest.sha256,x.pins.parts.sha256,1);
 F("exact_input_pack_receipt",old.intake_transport.original_delta_pack_receipt.path,o.intake_transport.original_delta_pack_receipt.path,1);
 F("restore_filename","restore_left624.py","restore_seam625.py");
 F("assembler_filename","reassemble_left624.py","reassemble_seam625.py");
 F("source_bundle_filename","seam_heads_left624_source.bundle","heads_source02_seam625_source.bundle",1);
 F("workflow_description","E8 Seam then Heads six endpoints on admitted LEFT624 strict verification","E8 Heads SOURCE02 three endpoints on admitted Seam625 strict verification",1);
 F("restore_step_description","admitted LEFT-on-Crop624 forest ancestry","admitted Seam625 forest ancestry",1);
 F("gate_step_description","Seam then Heads, six endpoints through the unchanged strict gate","Heads SOURCE02, three endpoints through the unchanged strict gate",1);
 return{wrapper,packer,assembler,transport,outer,workflow,groups,pins:{wrapper:wrapperPin,packer:packerPin,assembler:assemblerPin,transport:transportPin,outer:outerPin,workflow:G.textPin(workflow)},runtime_paths:[...workflow.matchAll(/^            \/(.+)$/gm)].map(m=>m[1])};
}