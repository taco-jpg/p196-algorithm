function deriveLeading312Native(cfg,bodies,G) {
 const clone=x=>JSON.parse(JSON.stringify(x)), text=id=>{if(typeof bodies[id]!=="string")throw Error("Missing body "+id);return bodies[id];}, pin=id=>G.textPin(text(id));
 const changes={};
 function patch(role,id,specs){let current=text(id);const groups=[];for(const sp of specs){const count=current.split(sp.before).length-1;if(!count||sp.count!==undefined&&count!==sp.count)throw Error("Literal count "+role+" "+sp.label+" "+count);const positions=[];let at=0;while((at=current.indexOf(sp.before,at))>=0){positions.push(at);at+=sp.before.length;}const before=G.textPin(current);const next=current.split(sp.before).join(sp.after);groups.push({label:sp.label,before:sp.before,after:sp.after,count,before_positions_utf16:positions,before_stage_pin:before,after_stage_pin:G.textPin(next)});current=next;}changes[role]={before:pin(id),after:G.textPin(current),groups};return current;}
 const oldOuter=JSON.parse(text(cfg.baseline.outer)), oldCI=oldOuter.wrapper.path.slice(0,-"/run_native.py".length);
 const input=cfg.input, source=cfg.source,ci=cfg.ci,cp=cfg.cp,module=cfg.target.module;
 const oldIntake=oldOuter.proof.intake_sha256,newIntake=input.validator.sha256,oldPrefix="e8-native-fixed-carry624-",newPrefix="e8-native-fixed-prefix624-";
 const oldWrapper=text(cfg.baseline.wrapper);
 const oldDoc=oldWrapper.slice(oldWrapper.indexOf('"""'),oldWrapper.indexOf('"""',oldWrapper.indexOf('"""')+3)+3);
 const oldInput=oldWrapper.slice(oldWrapper.indexOf("CROP_INPUT = "),oldWrapper.indexOf("\nTARGET_ORDER = "));
 const oldTargets=oldWrapper.slice(oldWrapper.indexOf("TARGET_ORDER = "),oldWrapper.indexOf("\nB = 1048576"));
 const wrapper=patch("wrapper",cfg.baseline.wrapper,[
 {label:"subject_docstring",before:oldDoc,after:'"""Native invocation for LeadingThreeTwelve and one endpoint from the exact admitted Prefix-on-Crop624 forest; all accepted modules are input only."""',count:1},
 {label:"current_validator_pin",before:oldIntake,after:newIntake,count:1},
 {label:"exact_actual_input_contract",before:oldInput,after:"CROP_INPUT = "+JSON.stringify(input.contract,null,4),count:1},
 {label:"exact_target_order",before:oldTargets,after:"TARGET_ORDER = [\n    "+JSON.stringify(module)+"\n]",count:1},
 {label:"current_wrapper_schema",before:oldOuter.schema,after:cfg.schema,count:1},
 {label:"matching_transport_pin",before:oldOuter.helpers.content_transport.sha256,after:input.transport.sha256,count:1},
 {label:"matching_packer_pin",before:pin(cfg.baseline.packer).sha256,after:G.textPin(text(cfg.baseline.packer).split(oldIntake).join(newIntake)).sha256,count:1},
 {label:"exact_accepted_input_status",before:"ORIGINAL_CARRY08_PASSED_PREFIX_FROM_FAILED_NATIVE_BATCH_INPUT_PLAN",after:input.plan_status,count:1},
 {label:"native_result_identifier_prefix",before:oldPrefix,after:newPrefix,count:2}
 ]);
 const packer=patch("packer",cfg.baseline.packer,[{label:"current_result_intake_pin",before:oldIntake,after:newIntake,count:1}]);
 const restore=patch("restore",cfg.baseline.restore,[{label:"matching_current_intake_pin",before:oldIntake,after:newIntake,count:1}]);
 if(restore!==text(input.transport.git_blob))throw Error("Matching transport must be exact6c");
 const assembler=patch("assembler",cfg.baseline.assembler,[
 {label:"archive_sha",before:"ZIP_SHA='e27092f49bcd81dee595e356f74f297fa265deb4b0b135108d117f53ffab100b'",after:"ZIP_SHA='"+input.archive_sha256+"'",count:1},
 {label:"archive_bytes",before:"ZIP_BYTES=281242406",after:"ZIP_BYTES="+input.archive_bytes,count:1},
 {label:"archive_git_metadata",before:"ZIP_GIT_BLOB='d8911e2075899bcf59417e4622536559967ab81d'",after:"ZIP_GIT_BLOB='"+input.archive_git_sha_metadata_only+"'",count:1},
 {label:"parts_manifest_sha",before:"MANIFEST_SHA='5d7b942ca86b904443047411ac01a9268fa64e989fd6f2a3eb024fab304231ea'",after:"MANIFEST_SHA='"+input.parts.sha256+"'",count:1},
 {label:"parts_manifest_bytes",before:"MANIFEST_BYTES=29691",after:"MANIFEST_BYTES="+input.parts.bytes,count:1},
 {label:"parts_directory",before:"PARTS_DIR='reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip'",after:"PARTS_DIR='"+input.parts_directory+"'",count:1},
 {label:"archive_location",before:"ARCHIVE_REL='reports/research/EightCarry08AfterTail623Intake01/52141792589/original_output/packed/intake_delta_content.zip'",after:"ARCHIVE_REL='"+input.archive_path+"'",count:1},
 {label:"original_artifact",before:"m['artifact_id']==17990293410",after:"m['artifact_id']==18014932510",count:1},
 {label:"original_crc",before:"m['original_crc32']==281224138",after:"m['original_crc32']=="+input.crc32,count:1},
 {label:"exact_part_count",before:"len(m['parts'])==68",after:"len(m['parts'])=="+input.part_count,count:1},
 {label:"recorded_part_count",before:"original_parts=68",after:"original_parts="+input.part_count,count:1}
 ]);
 const diagnostic=patch("diagnostic",cfg.baseline.diagnostic,[{label:"same_native_identifier_prefix",before:oldPrefix,after:newPrefix,count:1}]);
 const pins={wrapper:G.textPin(wrapper),packer:G.textPin(packer),restore:G.textPin(restore),assembler:G.textPin(assembler),diagnostic:G.textPin(diagnostic)};
 const p=clone(oldOuter);
 p.schema=cfg.schema;p.branch=cfg.branch;p.workflow_path=cfg.workflow;p.cohort_id=cfg.cohort;p.accepted_input=clone(input.contract);
 p.wrapper={path:ci+"/run_native.py",sha256:pins.wrapper.sha256,bytes:pins.wrapper.bytes};
 p.helpers.packer={path:ci+"/pack_native.py",sha256:pins.packer.sha256,bytes:pins.packer.bytes};
 p.helpers.content_transport={path:ci+"/restore_prefix624.py",sha256:pins.restore.sha256,bytes:pins.restore.bytes};
 p.helpers.delta_parts_reconstruction={path:ci+"/reassemble_prefix624.py",sha256:pins.assembler.sha256,bytes:pins.assembler.bytes};
 p.intake_transport.delta_archive={path:input.archive_path,sha256:input.archive_sha256,bytes:input.archive_bytes};
 p.intake_transport.delta_manifest_sha256=input.delta_manifest_sha256;
 p.intake_transport.delta_parts_manifest={path:input.parts_path,sha256:input.parts.sha256,bytes:input.parts.bytes};
 p.intake_transport.original_delta_pack_receipt={path:input.pack_receipt_path,sha256:input.pack_receipt.sha256,bytes:input.pack_receipt.bytes};
 p.proof.endpoint_count=1;p.proof.endpoint_counts=[1];p.proof.intake_sha256=newIntake;p.proof.plan_bytes=source.plan.bytes;p.proof.plan_path=source.prepared_plan_path;p.proof.plan_sha256=source.plan.sha256;
 p.proof.source_bundle={path:ci+"/assets/leading_three_twelve_prefix624_source.bundle",sha256:source.bundle.sha256,bytes:source.bundle.bytes};
 p.proof.source_commit=source.local_commit;p.proof.source_tree=source.local_tree;p.proof.target_count=1;p.proof.target_order=[module];
 const s=p.scope;
 s.accepted_input_kind="ACTUAL_ORIGINAL622_PLUS_CROP_AND_PREFIX_CLOCK_ONLY";
 delete s.accepted_Tail_and_Carry_are_unselected_inputs;s.accepted_Crop_and_Prefix_are_unselected_inputs=true;
 s.actual_input_root_acceptance=input.root;s.actual_input_contract=clone(input.contract);s.actual_input_map=input.map;s.actual_input_intake=input.receipt;s.actual_input_plan=input.plan;s.actual_input_pack_receipt=input.pack_receipt;s.actual_input_parts_manifest=input.parts;
 s.current_input_validator={...input.validator,path:"research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_v1.py"};
 s.mandatory_adjacent_historical_validator={...input.historical_validator,path:"research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_c458_history.py"};
 s.matching_transport=input.transport;s.current_input_helper_review=source.preparation_genuine;s.current_input_helper_consumption_contract=cfg.helper_contract;
 s.target_order=[module];s.endpoint_counts=[1];s.target_count=1;s.endpoint_count=1;
 s.mathematical_sources=[clone(cfg.target)];s.source_options=[{module,options:clone(cfg.target.options)}];s.same_cohort_edges=[];s.required_pending_predecessors={[module]:[]};
 s.accepted_dependency_count=102;s.original_dependency_count=100;delete s.accepted_tail_dependency_count;delete s.accepted_carry_dependency_count;s.accepted_crop_dependency_count=1;s.accepted_prefix_dependency_count=1;
 s.required_project_dependency_names=cfg.required_names;s.complete_required_accepted_records={path:cp+"/input/REQUIRED_102_RECORDS.json",...input.required};s.logical_closure_including_targets=103;
 s.native_prefix=newPrefix+cfg.cohort+"-";s.actual_source_semantic_review=source.admission;s.original_freeze_receipt=source.freeze;s.actual_source_original_receipt=source.publication;
 s.complete_original_source_subtree={...source.subtree,audit:source.whole};s.prepared_source_plan=source.plan;
 s.source_bundle_only={...source.bundle,source_commit:source.local_commit,source_tree:source.local_tree,remote_source_object_fetch_permitted:false,opaque_body_read_by_author:false};
 s.original_preparation=source.original_preparation;s.original_source_archives=source.original_archives;
 s.source_review_roles=[{module,review:source.genuine,source_API:source.api,status:"SOURCE_REVIEWED_UNCOMPILED"}];
 s.source_staging={changed_files:source.changed_files,staging:source.staging,source_validation:source.validation};
 s.previous_successful_ancestor=s.inherited_executed_baseline;s.inherited_executed_baseline=clone(cfg.baseline);
 s.actual_assembler_supplier={head:cfg.baseline.head,tree:cfg.baseline.tree,run:cfg.baseline.run,job:cfg.baseline.job,attempt:1,conclusion:"failure",qualification:"Original Fifth strict source failure occurred after this controller restored its input. The exact assembler algorithm was executed.",assembler:pin(cfg.baseline.assembler)};
 s.diagnostic_display={source:pins.diagnostic,original_bytes_only:true,exact_executed_algorithm:true,fixed_native_identifier_prefix_only:true};
 s.dispatch={branch:cfg.branch,workflow:cfg.workflow,attempt:1,activation_owner:"ROOT"};
 delete s.historical_identifier_CROP_INPUT_is_now_bound_to_exact_Carry624_contract;
 s.historical_identifier_CROP_INPUT_is_now_bound_to_exact_Prefix624_contract=true;
 s.runtime_source_materialization={aliases:[{path:p.proof.source_bundle.path,pin:source.bundle,origin_path:source.bundle.path,mode:"100644",type:"blob",opaque:true,body_read_by_author:false},{path:ci+"/assets/FREEZE_RECEIPT.json",pin:source.freeze,origin_path:source.subtree.path+"/original_output/freeze/FREEZE_RECEIPT.json",mode:"100644",type:"blob",opaque:false,body_read_by_author:true}],original_subtree_preserved:true,all_existing_hash_and_length_checks_preserved:true,algorithm_changed:false};
 s.source_root_binding=source.admission;s.accepted_Prefix_original_proof_acceptance=input.prefix_acceptance;s.all623_old_input_records_preserved=true;
 const outer=JSON.stringify(p,null,2)+"\n";pins.outer=G.textPin(outer);
 const oldWF=text(cfg.baseline.workflow),oldInputRoot="reports/research/EightCarry08AfterTail623Intake01/52141792589",newInputRoot="reports/research/EightPrefixClockAfterCrop623Intake01/52205591476";
 const lines=oldWF.split("\n"), sparseLines=lines.filter(x=>x.startsWith("            /"+oldInputRoot+"/"));
 if(sparseLines.length!==70)throw Error("Old input sparse list expected70");
 const oldSparse=sparseLines.join("\n"),parts=JSON.parse(text(input.parts.git_blob));
 const newSparse=[input.parts_path,...parts.parts.map(x=>x.path),input.pack_receipt_path].map(x=>"            /"+x).join("\n");
 const workflow=patch("workflow",cfg.baseline.workflow,[
 {label:"exact_input_sparse_checkout",before:oldSparse,after:newSparse,count:1},
 {label:"native_subject_slug",before:"e8-hosted-phase-nine-fifth-carry624-01",after:"e8-hosted-leading-three-twelve-prefix624-01"},
 {label:"control_directory",before:oldCI,after:ci},
 {label:"source_bundle_name",before:"phase_nine_fifth_carry624_source.bundle",after:"leading_three_twelve_prefix624_source.bundle"},
 {label:"input_assembly_program",before:"reassemble_carry624.py",after:"reassemble_prefix624.py"},
 {label:"input_restore_program",before:"restore_carry624.py",after:"restore_prefix624.py"},
 {label:"remaining_original_prefix",before:oldInputRoot,after:newInputRoot},
 {label:"remaining_original_artifact",before:"17990293410",after:"18014932510"},
 {label:"current_parts_manifest_hash",before:oldOuter.intake_transport.delta_parts_manifest.sha256,after:input.parts.sha256,count:1},
 {label:"current_wrapper_plan_hash",before:pin(cfg.baseline.outer).sha256,after:pins.outer.sha256,count:1},
 {label:"current_wrapper_hash",before:pin(cfg.baseline.wrapper).sha256,after:pins.wrapper.sha256,count:1},
 {label:"current_wrapper_bytes",before:"plan['wrapper']['bytes']=="+pin(cfg.baseline.wrapper).bytes,after:"plan['wrapper']['bytes']=="+pins.wrapper.bytes,count:1},
 {label:"current_packer_hash",before:pin(cfg.baseline.packer).sha256,after:pins.packer.sha256,count:1},
 {label:"diagnostic_hash",before:pin(cfg.baseline.diagnostic).sha256,after:pins.diagnostic.sha256,count:1},
 {label:"diagnostic_bytes",before:"= '"+pin(cfg.baseline.diagnostic).bytes+"'",after:"= '"+pins.diagnostic.bytes+"'",count:1},
 {label:"subject_display",before:"PhaseNineFifth",after:"LeadingThreeTwelve",count:2},
 {label:"endpoint_display",before:"two endpoints",after:"one endpoint",count:2},
 {label:"input_display",before:"Carry-on-Tail624",after:"Prefix-on-Crop624",count:2}
 ]);
 pins.workflow=G.textPin(workflow);
 const roots=[];for(const key of Object.keys(oldOuter)){if(JSON.stringify(oldOuter[key])!==JSON.stringify(p[key]))roots.push({key,before:oldOuter[key],after:p[key]});}
 changes.outer={before:pin(cfg.baseline.outer),after:pins.outer,root_groups:roots,serialization:"JSON.stringify(object,null,2)+newline"};
 return {schema:"p196.e8-leading312-prefix624-native01.generated-controls.v1",texts:{wrapper,packer,restore,assembler,diagnostic,outer,workflow},pins,derivation:changes,outer:p};
}