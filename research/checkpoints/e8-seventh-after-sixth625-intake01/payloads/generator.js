(function generateSeventhAfterSixth625(I,G){
 const J=k=>JSON.parse(I[k].text),T=k=>I[k].text,P=k=>I[k].pin,clone=x=>JSON.parse(JSON.stringify(x)),json=x=>JSON.stringify(x,null,2)+"\n";
 const py=x=>x===null?"None":x===true?"True":x===false?"False":typeof x==="string"?JSON.stringify(x):Array.isArray(x)?"["+x.map(py).join(", ")+"]":typeof x==="object"?"{"+Object.entries(x).map(([k,v])=>py(k)+": "+py(v)).join(", ")+"}":String(x);
 const C=J("config"),BP=J("baseline_plan"),SP=J("seventh_source_plan"),A=J("seventh_acceptance"),PA=J("actual_sixth625_admission"),pub=J("seventh_publication"),transport=J("original_native_transport"),parts=J("original_native_parts"),deltaParts=J("actual_input_parts"),pack=J("actual_input_pack_receipt"),prefix=C.control_prefix,slug=C.branch.slice("research/".length);
 const pinOf=(path,pin)=>({path,sha256:pin.sha256,bytes:pin.bytes}),leaf=(path,pin,opaque=false)=>({path,mode:"100644",type:"blob",pin,opaque});
 const row=suffix=>{const a=pub.files.filter(x=>x.path.endsWith(suffix));if(a.length!==1)throw Error("One original row required: "+suffix);return a[0];};
 const rowPin=x=>({git_blob:x.git_blob_sha,sha256:x.sha256,bytes:x.bytes});
 const original=row("/original_output/result_packet/native_result.zip"),bundle=row("/original_output/result_packet/native_source/native_source.bundle"),manifest=row("/original_archives/"+C.original_archive_id+"/PARTS.json"),transportRow=row("/original_output/result_packet/transport_artifact.json");
 const observation=pub.archive_directories.find(x=>x.artifact_id===C.original_archive_id),member=observation.members.find(x=>x.name==="result_packet/native_result.zip");
 if(!member||parts.artifact_id!==C.original_archive_id||parts.parts.length!==28||deltaParts.parts.length!==77)throw Error("Unexpected exact archive scope");
 const directory={schema:"e8-seventh-saved-original-archive-directory-v1",status:"EXACT_COMPLETE_SAVED_OUTER_DIRECTORY_NO_ORIGINAL_REACQUISITION",publication_receipt:P("seventh_publication"),archive_manifest:P("original_native_parts"),historical_first_collector_directory_observation:observation,selected_member:{...member,published_path:original.path,git_blob:original.git_blob_sha,sha256:original.sha256},originals_consumed_permanently:true,author_opaque_reads:0};
 const outputs={directory:json(directory)},dPin=G.textPin(outputs.directory),inverses={};
 function edit(name,source){
  let text=source;const groups=[];
  const replace=(label,old,value,wanted)=>{
   if(old===value)return;
   const offsets=[];let at=0;while((at=text.indexOf(old,at))!==-1){offsets.push(at);at+=old.length;}
   if(!offsets.length||(wanted!==undefined&&offsets.length!==wanted))throw Error(name+" substitution "+label+" occurrences "+offsets.length);
   const shifted=offsets.map((x,i)=>x+i*(value.length-old.length));
   for(const pos of [...offsets].reverse())text=text.slice(0,pos)+value+text.slice(pos+old.length);
   groups.push({label,old,new:value,old_offsets_utf16:offsets,new_offsets_utf16:shifted});
  };
  const assignment=(key,value)=>{const m=text.match(new RegExp("^"+key+"\\s*=\\s*[^\\n]+","m"));if(!m)throw Error("Missing assignment "+key);replace("constant:"+key,"\n"+m[0],"\n"+key+" = "+py(value),1);};
  return {replace,assignment,text:()=>text,finish:()=>{inverses[name]={baseline:G.textPin(source),current:G.textPin(text),ordered_groups:groups};return text;}};
 }
 let e=edit("result_reassembler",T("baseline_result_parts"));
 const values={ARCHIVE_SHA:observation.archive_sha256,ARCHIVE_BYTES:observation.archive_bytes,MANIFEST_SHA:P("original_native_parts").sha256,MANIFEST_BYTES:P("original_native_parts").bytes,PARTS_DIR:manifest.path.slice(0,-"/PARTS.json".length),DIRECTORY_REL:prefix+"/ORIGINAL_ARCHIVE_DIRECTORY.json",DIRECTORY_SHA:dPin.sha256,DIRECTORY_BYTES:dPin.bytes,MEMBER:member.name,MEMBER_SHA:original.sha256,MEMBER_BYTES:original.bytes,MEMBER_GIT:original.git_blob_sha,MEMBER_CRC:member.crc32,MEMBER_COMPRESSED:member.compressed_bytes,MEMBER_REL:original.path};
 for(const [k,v]of Object.entries(values))e.assignment(k,v);
 e.replace("artifact_id","==18002532410","=="+C.original_archive_id,2);
 e.replace("directory_schema","e8-sixth-saved-original-archive-directory-v1",directory.schema,1);
 e.replace("member_count","==1922","=="+observation.member_count,2);
 e.replace("expanded_bytes","304477602",String(observation.expanded_bytes),3);
 e.replace("record_member_count","outer_directory_entries=1922","outer_directory_entries="+observation.member_count,1);
 outputs.result_reassembler=e.finish();const resultReassemblerPin=G.textPin(outputs.result_reassembler);
 e=edit("parent_reassembler",T("baseline_delta_parts"));
 for(const[k,v]of Object.entries({ZIP_SHA:deltaParts.original_member_sha256,ZIP_BYTES:deltaParts.original_member_bytes,ZIP_GIT_BLOB:deltaParts.original_member_git_blob_sha,MANIFEST_SHA:P("actual_input_parts").sha256,MANIFEST_BYTES:P("actual_input_parts").bytes,PARTS_DIR:deltaParts.parts[0].path.slice(0,-"/part-000.bin".length),ARCHIVE_REL:deltaParts.original_member_path}))e.assignment(k,v);
 e.replace("artifact_id","==17990293410","=="+deltaParts.artifact_id,1);
 e.replace("exact_crc","==281224138","=="+deltaParts.original_crc32,1);
 e.replace("exact_part_count","len(m['parts'])==68","len(m['parts'])==77",1);
 e.replace("record_part_count","original_parts=68","original_parts=77",1);
 outputs.parent_reassembler=e.finish();const parentReassemblerPin=G.textPin(outputs.parent_reassembler);
 const resultPlan=clone(J("baseline_current_result_plan"));resultPlan.status="ORIGINAL_SEVENTH_PASSED_NATIVE_BATCH_INPUT_PLAN";resultPlan.transport_artifact=clone(transport);outputs.result_plan=json(resultPlan);const rpPin=G.textPin(outputs.result_plan);
 const oldPrefix="research/ci/e8_sixth_after_carry624_intake02_v1",oldSlug="e8-sixth-after-carry624-intake02";
 const helpers=clone(BP.helpers);for(const d of Object.values(helpers))d.path=d.path.replace(oldPrefix,prefix);
 helpers.delta_content=pinOf(prefix+"/restore_sixth625.py",P("baseline_output_transport"));
 helpers.delta_parts=pinOf(prefix+"/reassemble_sixth625.py",parentReassemblerPin);
 helpers.result_parts=pinOf(prefix+"/reassemble_seventh_original.py",resultReassemblerPin);
 const inputPartsPath=deltaParts.parts[0].path.slice(0,-"/part-000.bin".length)+"/PARTS.json";
 const artifacts={base:clone(BP.artifacts.base),delta:{archive:{bytes:deltaParts.original_member_bytes,sha256:deltaParts.original_member_sha256},manifest_sha256:pack.delta_manifest_sha256,parts_manifest:pinOf(inputPartsPath,P("actual_input_parts"))}};
 const originalFile={path:original.path,sha256:original.sha256,bytes:original.bytes,git_blob:original.git_blob_sha};
 artifacts.original_result={archive:{bytes:original.bytes,sha256:original.sha256},file:originalFile,outer_manifest:pinOf(manifest.path,P("original_native_parts")),directory:pinOf(prefix+"/ORIGINAL_ARCHIVE_DIRECTORY.json",dPin)};
 const source={base_commit:C.source.bundle_base,base_tree:C.source.bundle_base_tree,commit:C.source.commit,tree:C.source.tree,bundle:pinOf(bundle.path,rowPin(bundle)),proof_plan_path:C.source.plan_path,proof_plan_sha256:P("seventh_source_plan").sha256,proof_plan_bytes:P("seventh_source_plan").bytes};
 const originalIntake=clone(BP.original_intake);originalIntake.controller_sha256=P("baseline_current_validator").sha256;originalIntake.plan=pinOf(prefix+"/actual_parent/source_pins.json",P("baseline_current_result_plan"));
 const resultControl=clone(BP.result_intake);delete resultControl.plan;resultControl.controller_path=prefix+"/intake_after_scalar_moving622_reuse.py";
 const resultPlanControl=clone(resultPlan);delete resultPlanControl.status;delete resultPlanControl.transport_artifact;
 const expected={pairs:626,accepted_target_count:1,reused_existing_pair_count:625,parent_master_status:"passed",execution_sha256:transport.execution_sha256,gate_manifest_sha256:transport.gate_manifest_sha256,native_context_sha256:transport.native_context_sha256,native_run_id:transport.native_run_id,accepted_endpoint_count:2,excluded_target_order:[],unaccepted_objects:{}};
 const approvals={seventh:pinOf(prefix+"/accepted_seventh_root.json",P("seventh_acceptance")),sixth625:pinOf(prefix+"/accepted_sixth625_root.json",P("actual_sixth625_admission"))};
 e=edit("wrapper",T("baseline_outer"));
 e.replace("control_namespace",oldPrefix,prefix);
 e.replace("branch_namespace",oldSlug,slug);
 const constants={BRANCH:C.branch,WORKFLOW:C.workflow,SCHEMA:"e8-seventh-after-sixth625-original-results-intake-plan-v1",SOURCE:C.source.commit,SOURCE_TREE:C.source.tree,SOURCE_PLAN_PATH:C.source.plan_path,SOURCE_PLAN_SHA:P("seventh_source_plan").sha256,SOURCE_PLAN_BYTES:P("seventh_source_plan").bytes,BUNDLE_SHA:C.source.bundle.sha256,BUNDLE_BYTES:C.source.bundle.bytes,PARENT_INTAKE:P("baseline_current_validator").sha256,INPUT_TRANSPORT:P("baseline_output_transport").sha256,RESULT_INTAKE:P("baseline_current_validator").sha256,CONTROL_PREFIX:prefix,ORIGINAL_RESULT_FILE:originalFile,PARENT:C.parent_input,DELTA_ZIP:artifacts.delta.archive,DELTA_ARCHIVE_PATH:deltaParts.original_member_path,DELTA_MANIFEST:pack.delta_manifest_sha256,HELPERS:helpers,ARTIFACTS:{base:artifacts.base,delta:artifacts.delta},SOURCE_BINDING:source,ORIGINAL_INTAKE:originalIntake,RESULT_CONTROL:resultControl,RESULT_PLAN_CONTROL:resultPlanControl,TARGET_COUNTS:C.original_target_counts,EXPECTED_RESULT:expected,RESULT_ARTIFACT:artifacts.original_result,APPROVALS:approvals,TARGET_ORDER:[C.module],ACCEPTED_TARGET_ORDER:[C.module],PARENT_ANCESTRY:C.parent_ancestry};
 for(const[k,v]of Object.entries(constants))e.assignment(k,v);
 const oldApproval=e.text().slice(e.text().indexOf('    sixth_approval = read_json('),e.text().indexOf('    for item in ARTIFACTS.values():'));
 const approval=`    seventh_approval = read_json(pinned(controls, APPROVALS["seventh"]))
    sixth625_approval = read_json(pinned(controls, APPROVALS["sixth625"]))
    approved_targets = read_json(pinned(controls, p["result_intake"]["plan"]))["transport_artifact"]["accepted_targets"]
    need(set(approved_targets) == set(ACCEPTED_TARGET_ORDER) and
         approved_targets[ACCEPTED_TARGET_ORDER[0]] == {
             "source_sha256": seventh_approval["exact_tuple"]["source"]["sha256"],
             "object_sha256": seventh_approval["exact_tuple"]["object"]["sha256"],
             "receipt_sha256": seventh_approval["exact_tuple"]["target"]["sha256"]},
         "Accepted Seventh source/object/receipt differs from original result plan")
    need(seventh_approval["schema"] == ${py(A.schema)} and
         seventh_approval["status"] == ${py(A.status)} and
         seventh_approval["compiled"] is True and
         seventh_approval["new_accepted_modules"] == 1 and
         seventh_approval["new_accepted_endpoints"] == 2 and
         seventh_approval["new_accepted_runtime_maps"] == 0 and
         seventh_approval["exact_tuple"] == ${py(A.exact_tuple)} and
         seventh_approval["accepted_input"]["pairs"] == PARENT["pairs"] and
         seventh_approval["accepted_input"]["required_record_count"] == 105 and
         seventh_approval["accepted_input"]["all_full_records_equal"] is True and
         seventh_approval["accepted_input"]["accepted_inputs_recompiled"] is False and
         seventh_approval["accepted_input"]["accepted_inputs_replayed"] is False and
         seventh_approval["accepted_input"]["map"]["sha256"] == PARENT["modules_sha256"] and
         seventh_approval["accepted_input"]["receipt"]["sha256"] == PARENT["intake_receipt_sha256"] and
         seventh_approval["accepted_input"]["plan"]["sha256"] == PARENT["source_plan_sha256"] and
         seventh_approval["accepted_input"]["admission"] == ${py(P("actual_sixth625_admission"))} and
         seventh_approval["producer"] == ${py(A.producer)} and
         seventh_approval["official_same_object_replay"] is True and
         seventh_approval["imported_axiom_audit"] is True and
         seventh_approval["imported_full_type_print"] is False and
         seventh_approval["original_proof_receipts"]["strict"] == ${py(A.original_proof_receipts.strict)} and
         seventh_approval["original_proof_receipts"]["replay"] == ${py(A.original_proof_receipts.replay)} and
         seventh_approval["original_proof_receipts"]["imported_audit"] == ${py(A.original_proof_receipts.imported_audit)} and
         seventh_approval["original_proof_receipts"]["all_exit_codes_zero"] is True and
         seventh_approval["original_proof_receipts"]["all_wall_timeouts_false"] is True and
         seventh_approval["original_proof_receipts"]["same_object"] is True and
         seventh_approval["original_proof_receipts"]["source_unchanged"] is True and
         seventh_approval["original_proof_receipts"]["axioms"] == ${py(A.original_proof_receipts.axioms)} and
         seventh_approval["runtime_successor_map"] is None and
         seventh_approval["root_passed"] == len(seventh_approval["root_bindings"]) == 33 and
         all(item["pass"] is True for item in seventh_approval["root_bindings"]),
         "Exact accepted Seventh approval changed")
    need(sixth625_approval["schema"] == ${py(PA.schema)} and
         sixth625_approval["status"] == ${py(PA.status)} and
         sixth625_approval["verification"]["all_checks_pass"] is True and
         sixth625_approval["actual_input"]["kind"] == "ACTUAL_SIXTH_ON_CARRY625" and
         sixth625_approval["actual_input"]["pairs"] == PARENT["pairs"] and
         sixth625_approval["actual_input"]["map"]["sha256"] == PARENT["modules_sha256"] and
         sixth625_approval["actual_input"]["receipt"]["sha256"] == PARENT["intake_receipt_sha256"] and
         sixth625_approval["actual_input"]["plan"]["sha256"] == PARENT["source_plan_sha256"] and
         sixth625_approval["parent"]["all624_complete_records_unchanged"] is True and
         sixth625_approval["added"]["module"] == "P196.NeutralNineCap.EightBulkPhaseNineSixthProfile" and
         sixth625_approval["added"]["proof_reused_without_recompilation"] is True and
         sixth625_approval["added"]["new_mathematical_credit"] == 0 and
         sixth625_approval["ancestry"]["serial_native_edges"] == 3 and
         sixth625_approval["ancestry"]["maximum_effective_ancestry_depth"] == 19,
         "Exact actual Sixth625 parent approval changed")
`;
 e.replace("current_seventh_and_parent_approval_schema",oldApproval,approval,1);
 e.replace("two_accepted_endpoints",'TARGET_COUNTS["modules"] == 1 and expected["accepted_endpoint_count"] == 1','TARGET_COUNTS["modules"] == 1 and expected["accepted_endpoint_count"] == 2',1);
 e.replace("original_native_run",'"e8-native-fixed-carry624-sixth03-52173257909"',py(transport.native_run_id),1);
 e.replace("original_required_result_size",'old["required_result_intake"] == {"path": RESULT_INTAKE_PATH, "sha256": RESULT_INTAKE, "bytes": 90387}','old["required_result_intake"] == {"path": RESULT_INTAKE_PATH, "sha256": RESULT_INTAKE, "bytes": 95776}',1);
 e.replace("result_plan_status","ORIGINAL_SIXTH03_PASSED_NATIVE_BATCH_INPUT_PLAN",resultPlan.status,1);
 e.replace("parent_ancestry_edges",'actual["forest_ancestry"]["serial_native_edges"] == 2','actual["forest_ancestry"]["serial_native_edges"] == 3',1);
 e.replace("parent_ancestry_depth",'actual["forest_ancestry"]["maximum_effective_ancestry_depth"] == 18','actual["forest_ancestry"]["maximum_effective_ancestry_depth"] == 19',1);
 e.replace("result_ancestry_edges",'ancestry["serial_native_edges"] == 3 and ancestry["maximum_effective_ancestry_depth"] == 19','ancestry["serial_native_edges"] == 4 and ancestry["maximum_effective_ancestry_depth"] == 20',1);
 e.replace("two_exact_endpoint_names",'len(core["endpoints"]) == 1',"core[\"endpoints\"] == "+py(C.endpoints),1);
 e.replace("exact_target_receipt",'"123990a7ef0741583513d31f4b36fb8910a2df2bbc866ed675801236a85f9e9d"',py(P("seventh_target").sha256),1);
 e.replace("restored_directory","accepted624","accepted625");
 e.replace("restore_label",'"restore624"','"restore625"',1);
 e.replace("restored_status","EXACT_SOURCE_AND_CARRY624_RESTORED","EXACT_SOURCE_AND_SIXTH625_RESTORED");
 e.replace("intake_status","ORIGINAL_AFTER_CARRY624_SIXTH_INTAKE_PASS","ORIGINAL_AFTER_SIXTH625_SEVENTH_INTAKE_PASS");
 e.replace("parent_descriptions"," Carry624"," Sixth625");
 e.replace("target_descriptions","Sixth03","Seventh");
 e.replace("parent_python_alias","original_carry624","original_sixth625");
 outputs.wrapper=e.finish();const wrapperPin=G.textPin(outputs.wrapper);
 const outer={...clone(BP),schema:constants.SCHEMA,branch:C.branch,workflow_path:C.workflow,runner:pinOf(prefix+"/hosted_prefix_intake.py",wrapperPin),helpers,artifacts,source,original_intake:originalIntake,result_intake:{...resultControl,plan:pinOf(prefix+"/actual_result/source_pins.json",rpPin)},accepted_parent:clone(C.parent_input),expected_result:expected,approvals};
 outputs.outer=json(outer);const outerPin=G.textPin(outputs.outer);
 const runtime=[
 leaf(C.workflow,{git_blob:"PENDING_WORKFLOW",sha256:"PENDING_WORKFLOW",bytes:0}),
 leaf(inputPartsPath,P("actual_input_parts")),
 ...deltaParts.parts.map(x=>leaf(x.path,rowPin(x),true)),
 leaf(deltaParts.original_member_path.replace(/intake_delta_content\.zip$/,"PACK_RECEIPT.json"),P("actual_input_pack_receipt")),
 leaf(manifest.path,P("original_native_parts")),
 ...parts.parts.map(x=>leaf(x.path,rowPin(x),true)),
 leaf(bundle.path,rowPin(bundle),true),leaf(transportRow.path,P("original_native_transport")),
 leaf(prefix+"/ORIGINAL_ARCHIVE_DIRECTORY.json",dPin),leaf(prefix+"/accepted_seventh_root.json",P("seventh_acceptance")),leaf(prefix+"/accepted_sixth625_root.json",P("actual_sixth625_admission")),
 leaf(prefix+"/actual_parent/source_pins.json",P("baseline_current_result_plan")),leaf(prefix+"/actual_result/source_pins.json",rpPin),
 leaf(prefix+"/hosted_prefix_intake.py",wrapperPin),leaf(prefix+"/intake_after_scalar_moving622_c458_history.py",P("baseline_c458_history")),leaf(prefix+"/intake_after_scalar_moving622_c6b42d5_history.py",P("baseline_c6b_history")),
 leaf(prefix+"/intake_after_scalar_moving622_reuse.py",P("baseline_current_validator")),leaf(prefix+"/intake_delta_content_transport_after622_v1.py",P("baseline_output_transport")),leaf(prefix+"/plan.json",outerPin),
 leaf(prefix+"/reassemble_seventh_original.py",resultReassemblerPin),leaf(prefix+"/reassemble_sixth625.py",parentReassemblerPin),leaf(prefix+"/restore_sixth625.py",P("baseline_output_transport")),
 leaf(BP.artifacts.base.parts_manifest.path,P("base_parts_manifest")),leaf(BP.helpers.base_content.path,P("baseline_base_content")),leaf(BP.helpers.base_parts.path,P("baseline_base_parts"))
 ];
 const oldBindings=J("baseline_runtime_bindings").bindings;
 for(const r of J("base_parts_manifest").parts){const path=BP.artifacts.base.parts_manifest.path.slice(0,-"/PARTS.json".length)+"/"+r.path;const old=oldBindings.find(x=>x.path===path);if(!old)throw Error("Missing inherited base part "+path);runtime.push(leaf(path,{git_blob:old.selected.sha,sha256:r.sha256,bytes:r.bytes},true));}
 runtime.sort((a,b)=>a.path.localeCompare(b.path));if(new Set(runtime.map(x=>x.path)).size!==runtime.length)throw Error("Duplicate runtime path");
 e=edit("workflow",T("baseline_workflow"));
 e.replace("control_namespace",oldPrefix,prefix);e.replace("branch_namespace",oldSlug,slug);
 e.replace("plan_digest",I.baseline_plan.pin.sha256,outerPin.sha256,1);
 e.replace("result_assembler_filename","reassemble_sixth_original.py","reassemble_seventh_original.py");
 e.replace("parent_assembler_filename","reassemble_carry624.py","reassemble_sixth625.py");
 e.replace("parent_transport_filename","restore_carry624.py","restore_sixth625.py");
 e.replace("result_original_prefix","reports/research/EightSixth03Carry624Native01/52173257909",C.original_prefix);
 e.replace("result_archive_id","18002532410",String(C.original_archive_id));
 e.replace("result_archive_manifest",BP.artifacts.original_result.outer_manifest.sha256,P("original_native_parts").sha256);
 e.replace("result_directory",BP.artifacts.original_result.directory.sha256,dPin.sha256);
 e.replace("restored_directory","accepted624","accepted625");
 e.replace("parent_descriptions"," Carry624"," Sixth625");
 e.replace("target_descriptions","Sixth03","Seventh");
 e.replace("result_reconstruction_receipt","sixth-original-reconstruction.json","seventh-original-reconstruction.json");
 e.replace("own_receipt_retry_field","original_sixth_native_retried","original_seventh_native_retried",1);
 const beforeSparse=e.text().split("          sparse-checkout: |\n")[1].split("          sparse-checkout-cone-mode:")[0],afterSparse=runtime.map(x=>"            /"+x.path+"\n").join("");
 e.replace("complete_runtime_sparse_paths",beforeSparse,afterSparse,1);outputs.workflow=e.finish();
 runtime.find(x=>x.path===C.workflow).pin=G.textPin(outputs.workflow);
 outputs.runtime=json({schema:"p196.e8.seventh-after-sixth625-intake01.exact-runtime-checkout.v1",status:"EXACT_SELECTED_CURRENT_BINDINGS_PENDING_PHYSICAL_READBACK",fixed_parent:C.fixed_parent,branch:C.branch,workflow:C.workflow,total_paths:runtime.length,ordinary_paths:runtime.filter(x=>!x.opaque).length,opaque_metadata_only_paths:runtime.filter(x=>x.opaque).length,leaves:runtime});
 const jsonDelta=(before,after)=>({baseline:G.textPin(json(before)),current:G.textPin(json(after)),before_order:Object.keys(before),after_order:Object.keys(after),groups:[...new Set([...Object.keys(before),...Object.keys(after)])].filter(k=>JSON.stringify(before[k])!==JSON.stringify(after[k])).map(k=>({path:[k],before_present:Object.hasOwn(before,k),after_present:Object.hasOwn(after,k),...(Object.hasOwn(before,k)?{before:before[k]}:{}),...(Object.hasOwn(after,k)?{after:after[k]}:{})}))});
 inverses.outer=jsonDelta(BP,outer);inverses.result_plan=jsonDelta(J("baseline_current_result_plan"),resultPlan);
 outputs.inverse=json({schema:"p196.e8.seventh-after-sixth625-intake01.complete-exact-inverse.v1",status:"AUTHOR_DERIVATION",baseline:C.baseline,subject_branch:C.branch,files:inverses,unchanged_complete_helpers:{validator:P("baseline_current_validator"),input_transport:P("baseline_output_transport"),output_transport:P("baseline_output_transport"),c6b:P("baseline_c6b_history"),c458:P("baseline_c458_history"),base_parts:P("baseline_base_parts"),base_content:P("baseline_base_content")},limits_unchanged:true});
 return outputs;
})
