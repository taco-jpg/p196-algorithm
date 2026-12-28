function buildPostLateNative(x,H,G){
 const c=x.config,old=JSON.parse(x.baseline_outer),fp=JSON.parse(x.frozen_plan),ad=JSON.parse(x.actual_admission),ia=JSON.parse(x.input_admission),parts=JSON.parse(x.parts),pack=JSON.parse(x.pack_receipt),fr=JSON.parse(x.freeze);
 const cp=c.checkpoint,ci=c.control_directory,oldci="research/ci/e8_phase_nine_fifth_carry624_native01_v1",tag=c.branch.slice("research/".length),oldtag="e8-hosted-phase-nine-fifth-carry624-01";
 const pairs=fp.native_input,groups={wrapper:[],packer:[],assembler:[],transport:[],workflow:[],outer:[]};
 const replace=(s,name,before,after,list,expected)=>{const n=s.split(before).length-1;if(!n||(expected!==undefined&&n!==expected)||before===after)throw Error("literal "+name+" "+n);const offsets=[];let start=0;for(let i=0;i<n;i++){const z=s.indexOf(before,start);offsets.push(z);start=z+before.length;}list.push({name,before,after,occurrences:n,offsets_utf16:offsets});return s.split(before).join(after);};
 const packer=replace(x.baseline_packer,"exact_result_intake_validator",old.proof.intake_sha256,fp.required_result_intake.sha256,groups.packer,1),packerPin=G.textPin(packer);
 let wrapper=x.baseline_wrapper;
 const W=(name,before,after,n)=>{wrapper=replace(wrapper,name,before,after,groups.wrapper,n);};
 W("module_description",'"""Native invocation for PhaseNineFifth and two endpoints from the exact admitted Carry-on-Tail624 forest; all accepted modules are input only."""','"""Native invocation: PostSeven then LateFifteen, four endpoints from exact admitted Foundation-on-Crop624; accepted modules are input only."""',1);
 W("selected_exact_validator",old.proof.intake_sha256,fp.intake_sha256,1);
 const oldContract=wrapper.slice(wrapper.indexOf("CROP_INPUT = {"),wrapper.indexOf("\nTARGET_ORDER ="));
 const newContract="CROP_INPUT = "+JSON.stringify({pairs:pairs.pairs,source_plan_sha256:pairs.source_plan_sha256,intake_receipt_sha256:pairs.intake_receipt_sha256,modules_sha256:pairs.modules_sha256},null,4);
 W("exact_Foundation624_contract",oldContract,newContract,1);
 const orderStart=wrapper.indexOf("TARGET_ORDER = ["),orderEnd=wrapper.indexOf("\nB =",orderStart);
 W("two_ordered_targets",wrapper.slice(orderStart,orderEnd),"TARGET_ORDER = "+JSON.stringify(fp.target_order,null,4),1);
 W("fixed_current_schema",old.schema,"e8-hosted-native-fixed-foundation624-postseven-late-wrapper-plan-v1",1);
 W("fixed_two_target_count",'assert type(p["proof"]["target_count"]) is int and p["proof"]["target_count"] == 1','assert type(p["proof"]["target_count"]) is int and p["proof"]["target_count"] == 2',1);
 W("exact_admitted_parent_status",'ORIGINAL_CARRY08_PASSED_PREFIX_FROM_FAILED_NATIVE_BATCH_INPUT_PLAN',JSON.parse(x.input_plan).status,1);
 W("exact_selected_transport_digest",old.helpers.content_transport.sha256,x.pins.transport.sha256,1);
 W("exact_selected_packer_digest",old.helpers.packer.sha256,packerPin.sha256,1);
 let assembler=x.baseline_assembler;
 const A=(name,before,after,n=1)=>{assembler=replace(assembler,name,before,after,groups.assembler,n);};
 A("exact_archive_sha",old.intake_transport.delta_archive.sha256,parts.original_member_sha256);
 A("exact_archive_bytes","ZIP_BYTES=281242406","ZIP_BYTES="+parts.original_member_bytes);
 A("exact_uncreated_whole_hash","d8911e2075899bcf59417e4622536559967ab81d",parts.original_member_git_blob_sha);
 A("exact_manifest_sha",old.intake_transport.delta_parts_manifest.sha256,x.pins.parts.sha256);
 A("exact_manifest_bytes","MANIFEST_BYTES=29691","MANIFEST_BYTES="+x.pins.parts.bytes);
 const newPrefix=ia.originals.original_prefix,newPartsDir=parts.parts[0].path.slice(0,parts.parts[0].path.lastIndexOf("/"));
 A("exact_parts_path","reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip",newPartsDir);
 A("exact_archive_path",old.intake_transport.delta_archive.path,parts.original_member_path);
 A("exact_original_artifact",'m[\'artifact_id\']==17990293410',"m['artifact_id']=="+parts.artifact_id);
 A("exact_original_crc",'m[\'original_crc32\']==281224138',"m['original_crc32']=="+parts.original_crc32);
 A("exact_part_count",'len(m[\'parts\'])==68',"len(m['parts'])=="+parts.parts.length);
 A("exact_part_count_receipt","original_parts=68","original_parts="+parts.parts.length);
 const transport=replace(x.baseline_transport,"exact_input_validator",old.proof.intake_sha256,fp.intake_sha256,groups.transport,1);
 if(transport!==x.transport)throw Error("selected established transport mismatch");
 const wrapperPin=G.textPin(wrapper),assemblerPin=G.textPin(assembler),transportPin=G.textPin(transport);
 const o=JSON.parse(x.baseline_outer);
 o.schema="e8-hosted-native-fixed-foundation624-postseven-late-wrapper-plan-v1";o.branch=c.branch;o.workflow_path=c.workflow;o.cohort_id=c.cohort_id;o.accepted_input=pairs;
 o.wrapper={path:ci+"/run_native.py",sha256:wrapperPin.sha256,bytes:wrapperPin.bytes};
 o.helpers.content_transport={path:ci+"/restore_foundation624.py",sha256:transportPin.sha256,bytes:transportPin.bytes};
 o.helpers.delta_parts_reconstruction={path:ci+"/reassemble_foundation624.py",sha256:assemblerPin.sha256,bytes:assemblerPin.bytes};
 o.helpers.packer={path:ci+"/pack_native.py",sha256:packerPin.sha256,bytes:packerPin.bytes};
 o.intake_transport.delta_archive={path:parts.original_member_path,sha256:parts.original_member_sha256,bytes:parts.original_member_bytes};
 o.intake_transport.delta_manifest_sha256=pack.delta_manifest_sha256;
 o.intake_transport.delta_parts_manifest={path:newPartsDir+"/PARTS.json",sha256:x.pins.parts.sha256,bytes:x.pins.parts.bytes};
 o.intake_transport.original_delta_pack_receipt={path:newPrefix+"/original_output/packed/PACK_RECEIPT.json",sha256:x.pins.pack_receipt.sha256,bytes:x.pins.pack_receipt.bytes};
 o.proof.target_count=2;o.proof.target_order=fp.target_order;o.proof.endpoint_count=4;o.proof.endpoint_counts=[2,2];o.proof.intake_sha256=fp.intake_sha256;
 o.proof.plan_path=fr.source_plan.path;o.proof.plan_sha256=x.pins.frozen_plan.sha256;o.proof.plan_bytes=x.pins.frozen_plan.bytes;
 o.proof.source_bundle={path:ci+"/assets/postseven_late_foundation624_source.bundle",sha256:ad.bundle.sha256,bytes:ad.bundle.bytes};
 o.proof.source_commit=fr.source_commit;o.proof.source_tree=fr.source_tree;
 o.scope={
 P196_verdict:"UNDECIDED",new_source_frozen:true,new_targets_verified:0,new_gate_invoked:false,new_mathematical_acceptance:false,source_only_until_actual_native_gates:true,
 accepted_input_kind:"ACTUAL_CROP623_PLUS_PREVIOUSLY_ACCEPTED_FOUNDATION_ONLY",accepted_input_pairs:624,accepted_sources_recompiled:false,accepted_objects_replayed:false,
 original623_complete_records_unchanged:true,accepted_Crop_and_Foundation_are_unselected_inputs:true,other_distinct_input_maps_not_merged:true,
 actual_input_root_acceptance:x.pins.input_admission,actual_input_contract:pairs,actual_input_map:ia.actual.map,actual_input_intake:ia.actual.receipt,actual_input_plan:ia.actual.plan,
 actual_input_pack_receipt:x.pins.pack_receipt,actual_input_parts_manifest:x.pins.parts,current_input_validator:{...x.pins.input_validator,path:fp.intake_path},
 mandatory_adjacent_historical_validator:{...x.pins.c458,path:"research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_c458_history.py"},
 matching_transport:transportPin,matching_transport_executed_source_preparation:{head:"6b35fe1e18d402db880883ce8eec0ed861398223",run:52215450700,job:161468891436,conclusion:"success",packet:x.pins.preparation_packet},
 target_order:fp.target_order,endpoint_counts:[2,2],target_count:2,endpoint_count:4,
 mathematical_sources:ad.sources.map(s=>({...fp.modules[s.module],git_blob:s.source.git_blob,source_status:"SOURCE_REVIEWED_UNCOMPILED"})),
 source_options:Object.values(fp.modules).map(m=>({module:m.module,options:m.options})),same_cohort_edges:[{module:fp.target_order[1],imports:[fp.target_order[0]]}],
 required_pending_predecessors:{[fp.target_order[0]]:[],[fp.target_order[1]]:[fp.target_order[0]]},
 accepted_dependency_count:102,original_dependency_count:100,accepted_crop_dependency_count:1,accepted_foundation_dependency_count:1,
 required_project_dependency_names:JSON.parse(x.required102).topological_order,
 complete_required_accepted_records:{path:cp+"/input/REQUIRED_102_RECORDS.json",...x.pins.required102},
 logical_closure_including_targets:104,native_prefix:"e8-native-fixed-carry624-"+c.cohort_id+"-",native_context:null,actual_native_result:null,independent_current_control_review:null,
 actual_source_semantic_review:x.pins.actual_admission,original_freeze_receipt:x.pins.freeze,actual_source_original_receipt:ad.collector.publication,
 complete_original_source_subtree:{...ad.collector.original_subtree,audit:ad.collector.whole},prepared_source_plan:x.pins.frozen_plan,
 source_bundle_only:{git_blob:ad.bundle.git_blob_sha,sha256:ad.bundle.sha256,bytes:ad.bundle.bytes,path:ad.bundle.path,source_commit:fr.source_commit,source_tree:fr.source_tree,remote_source_object_fetch_permitted:false,opaque_body_read_by_author:false},
 original_preparation:{...ad.source_preparation,attempt:1,conclusion:"success",own_log:"CONSUMED_FOREVER"},original_source_archives:Object.fromEntries(ad.collector.originals.map(id=>[id,"CONSUMED_FOREVER"])),
 source_pair_genuine:x.pins.source_genuine,complete_source_pair_API:x.pins.source_API,source_staging:{changed_files:ad.changed_files,staging:ad.staging,source_validation:ad.source_validation},
 result_packer_binding:{before:x.pins.baseline_packer,after:packerPin,sole_changed_global:"RESULT_INTAKE",required_result_intake:fp.required_result_intake,all20_function_bodies_unchanged:true},
 resource_limits_unchanged:true,source_helper_invocations_by_author:0,compiler_invocations_by_author:0,checker_invocations_by_author:0,original_acquisitions_by_author:0,
 executed_native_control_baseline:{...c.executed_baseline,wrapper:x.pins.baseline_wrapper,outer_plan:x.pins.baseline_outer,workflow:x.pins.baseline_workflow,all_generic_gate_algorithms_retained:true},
 diagnostic_display:{source:x.pins.diagnostic,original_bytes_only:true,byte_identical_to_executed_baseline:true},
 dispatch:{branch:c.branch,workflow:c.workflow,attempt:1,activation_owner:"ROOT"},
 inherited_CROP_INPUT_and_fixed_carry624_internal_labels:"Historical identifiers only; their full fixed input contract is exact admitted Foundation624.",
 runtime_source_materialization:{aliases:[
 {path:o.proof.source_bundle.path,pin:{git_blob:ad.bundle.git_blob_sha,sha256:ad.bundle.sha256,bytes:ad.bundle.bytes},origin_path:ad.bundle.path,mode:"100644",type:"blob",opaque:true,body_read_by_author:false},
 {path:ci+"/assets/FREEZE_RECEIPT.json",pin:x.pins.freeze,origin_path:ad.collector.original_subtree.path+"/original_output/freeze/FREEZE_RECEIPT.json",mode:"100644",type:"blob",opaque:false,body_read_by_author:true}
 ],original_subtree_preserved:true,all_existing_hash_and_length_checks_preserved:true,algorithm_changed:false},
 no_source_proof_replay_or_companion_targets:true,source_root_binding:x.pins.actual_admission};
 const get=(v,path)=>path.split(".").reduce((a,k)=>a?.[k],v),roots=["schema","branch","workflow_path","wrapper","accepted_input","cohort_id","scope",...Object.keys(o.helpers).map(k=>"helpers."+k),...Object.keys(o.proof).map(k=>"proof."+k),...Object.keys(o.intake_transport).map(k=>"intake_transport."+k)];
 for(const path of roots){const before=get(old,path),after=get(o,path);if(JSON.stringify(before)!==JSON.stringify(after))groups.outer.push({path,before_exists:before!==undefined,before:before??null,after});}
 const outer=JSON.stringify(o,null,2)+"\n",outerPin=G.textPin(outer);
 let workflow=x.baseline_workflow;const F=(name,before,after,n)=>{workflow=replace(workflow,name,before,after,groups.workflow,n);};
 F("branch_workflow_artifacts_and_job_root",oldtag,tag);
 F("control_directory",oldci,ci);
 F("outer_plan_hash",x.pins.baseline_outer.sha256,outerPin.sha256,1);
 F("wrapper_hash",x.pins.baseline_wrapper.sha256,wrapperPin.sha256,1);
 F("packer_hash",old.helpers.packer.sha256,packerPin.sha256,1);
 F("wrapper_bytes","plan['wrapper']['bytes']=="+x.pins.baseline_wrapper.bytes,"plan['wrapper']['bytes']=="+wrapperPin.bytes,1);
 F("actual_input_prefix","reports/research/EightCarry08AfterTail623Intake01/52141792589",newPrefix);
 F("actual_input_original_member","/original_member_parts/17990293410/","/original_member_parts/"+parts.artifact_id+"/");
 F("remove_absent_part_067","            /"+newPartsDir+"/part-066.bin\n            /"+newPartsDir+"/part-067.bin\n","            /"+newPartsDir+"/part-066.bin\n",1);
 F("actual_parts_manifest_hash",old.intake_transport.delta_parts_manifest.sha256,x.pins.parts.sha256,1);
 F("restore_filename","restore_carry624.py","restore_foundation624.py");
 F("assembler_filename","reassemble_carry624.py","reassemble_foundation624.py");
 F("bundle_filename","phase_nine_fifth_carry624_source.bundle","postseven_late_foundation624_source.bundle",1);
 F("workflow_description","E8 PhaseNineFifth two endpoints on admitted Carry-on-Tail624 strict verification","E8 PostSeven then LateFifteen four endpoints on admitted Foundation624 strict verification",1);
 F("restore_step_description","admitted Carry-on-Tail624 forest ancestry","admitted Foundation-on-Crop624 forest ancestry",1);
 F("gate_step_description","PhaseNineFifth and two endpoints through the unchanged strict gate","PostSeven then LateFifteen, four endpoints through the unchanged strict gate",1);
 return{wrapper,packer,assembler,transport,outer,workflow,groups,pins:{wrapper:wrapperPin,packer:packerPin,assembler:assemblerPin,transport:transportPin,outer:outerPin,workflow:G.textPin(workflow)},runtime_paths:[...workflow.matchAll(/^            \/(.+)$/gm)].map(m=>m[1])};
}
