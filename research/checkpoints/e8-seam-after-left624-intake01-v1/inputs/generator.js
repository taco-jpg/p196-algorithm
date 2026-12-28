function BuildSeamIntake(I,B,G){
  const text=k=>B[I.files[k].git_blob].text, obj=k=>JSON.parse(text(k));
  const pin=s=>G.textPin(s), json=v=>JSON.stringify(v,null,2)+"\n", clone=v=>JSON.parse(JSON.stringify(v));
  const py=v=>v===null?"None":v===true?"True":v===false?"False":typeof v==="string"?JSON.stringify(v):Array.isArray(v)?"["+v.map(py).join(", ")+"]":typeof v==="object"?"{"+Object.entries(v).map(([k,x])=>py(k)+": "+py(x)).join(", ")+"}":String(v);
  const transitions=[];
  function edit(role,source){
    const q={role,before:pin(source),source,groups:[]};
    q.replace=(label,old,value,expected)=>{
      if(old===value)return;
      const count=q.source.split(old).length-1;
      if(!old||count<1||(expected!==undefined&&count!==expected))throw Error(role+" "+label+" occurrences "+count+" expected "+expected);
      const before=pin(q.source),positions=[];let at=0,shift=0;
      while((at=q.source.indexOf(old,at))!==-1){positions.push({old_start_utf16:at,new_start_utf16:at+shift});shift+=value.length-old.length;at+=old.length;}
      q.source=q.source.split(old).join(value);
      q.groups.push({label,old,new:value,occurrences:count,positions,before,after:pin(q.source)});
    };
    q.constant=(name,value,spacing=" = ")=>{
      const line=q.source.split("\n").filter(l=>l.startsWith(name+spacing));
      if(line.length!==1)throw Error("constant "+name);
      q.replace("constant:"+name,line[0],name+spacing+py(value),1);
    };
    q.finish=()=>{const {role,before,groups,source}=q;let back=source;for(const g of groups.slice().reverse()){if(pin(back).git_blob!==g.after.git_blob)throw Error("inverse step source "+role+"/"+g.label);for(const p of g.positions.slice().reverse()){if(back.slice(p.new_start_utf16,p.new_start_utf16+g.new.length)!==g.new)throw Error("inverse span "+role+"/"+g.label);back=back.slice(0,p.new_start_utf16)+g.old+back.slice(p.new_start_utf16+g.new.length);}if(pin(back).git_blob!==g.before.git_blob)throw Error("inverse step result "+role+"/"+g.label);}if(back!==text(role))throw Error("inverse whole "+role);transitions.push({role,before,after:pin(source),groups});return source;};
    return q;
  }
  const oldOuter=obj("baseline_outer"),oldDirectory=obj("baseline_directory"),oldResult=obj("baseline_result");
  const root=obj("root_seam"),left=obj("root_left"),source=obj("source_plan"),master=obj("original_master"),nativeSource=obj("native_source_manifest");
  const pub=obj("original_publication"),parentParts=obj("parent_parts"),originalParts=obj("original_parts"),parentReceipt=obj("left_receipt");
  const prefix=I.control_directory,oldPrefix=oldOuter.runner.path.slice(0,oldOuter.runner.path.lastIndexOf("/")),newSlug=I.branch.slice("research/".length),oldSlug=oldOuter.branch.slice("research/".length);
  const member=I.original_member,archive=I.original_archive,observation=pub.archive_directories.find(x=>x.artifact_id===archive.artifact_id);
  if(!observation||observation.members.length!==archive.member_count)throw Error("directory observation");
  const directory=clone(oldDirectory);
  directory.schema="e8-seam-saved-original-archive-directory-v1";
  directory.publication_receipt=I.files.original_publication;
  directory.archive_manifest=I.files.original_parts;
  directory.historical_first_collector_directory_observation=observation;
  directory.selected_member={...observation.members.find(x=>x.name===member.name),published_path:member.path,git_blob:member.git_blob,sha256:member.sha256};
  const directoryText=json(directory),directoryPin=pin(directoryText);
  const ar=edit("baseline_assembler",text("baseline_assembler"));
  const arConstants={ARCHIVE_SHA:archive.sha256,ARCHIVE_BYTES:archive.bytes,MANIFEST_SHA:I.files.original_parts.sha256,MANIFEST_BYTES:I.files.original_parts.bytes,PARTS_DIR:I.original_prefix+"/original_archives/"+archive.artifact_id,DIRECTORY_REL:prefix+"/ORIGINAL_ARCHIVE_DIRECTORY.json",DIRECTORY_SHA:directoryPin.sha256,DIRECTORY_BYTES:directoryPin.bytes,MEMBER_SHA:member.sha256,MEMBER_BYTES:member.bytes,MEMBER_GIT:member.git_blob,MEMBER_CRC:member.crc32,MEMBER_COMPRESSED:member.compressed_bytes,MEMBER_REL:member.path};
  for(const [k,v]of Object.entries(arConstants))ar.constant(k,v,"=");
  ar.replace("original artifact ID","18006780921",String(archive.artifact_id),2);
  ar.replace("directory schema","e8-left-saved-original-archive-directory-v1",directory.schema,1);
  ar.replace("complete member count","1948",String(archive.member_count),3);
  ar.replace("complete expanded bytes","295647224",String(archive.expanded_bytes),3);
  const assemblerText=ar.finish(),assemblerPin=pin(assemblerText);
  const pr=edit("baseline_parent_assembler",text("baseline_parent_assembler"));
  const parentPartsDir=parentParts.parts[0].path.slice(0,parentParts.parts[0].path.lastIndexOf("/"));
  const prConstants={ZIP_SHA:parentParts.original_member_sha256,ZIP_BYTES:parentParts.original_member_bytes,ZIP_GIT_BLOB:parentParts.original_member_git_blob_sha,MANIFEST_SHA:I.files.parent_parts.sha256,MANIFEST_BYTES:I.files.parent_parts.bytes,PARTS_DIR:parentPartsDir,ARCHIVE_REL:parentParts.original_member_path};
  for(const [k,v]of Object.entries(prConstants))pr.constant(k,v,"=");
  pr.replace("parent packed artifact ID","17950832600",String(parentParts.artifact_id),1);
  pr.replace("parent packed CRC","829842752",String(parentParts.original_crc32),1);
  pr.replace("parent part cardinality guard","len(m['parts'])==57","len(m['parts'])=="+parentParts.parts.length,1);
  pr.replace("parent part cardinality receipt","original_parts=57","original_parts="+parentParts.parts.length,1);
  const parentAssemblerText=pr.finish(),parentAssemblerPin=pin(parentAssemblerText);
  const result=clone(oldResult);
  result.status="ORIGINAL_SEAM_PASSED_PREFIX_FROM_FAILED_NATIVE_BATCH_INPUT_PLAN";
  const ap=result.transport_artifact;
  Object.assign(ap,{bytes:member.bytes,sha256:member.sha256,gate_manifest_sha256:I.files.original_artifact_manifest.sha256,gate_manifest_entries:Object.keys(obj("original_artifact_manifest")).length,execution_sha256:I.files.original_master.sha256,source_plan_sha256:I.files.source_plan.sha256,source_commit:I.current_source.commit,baseline_intake_receipt_sha256:I.actual_parent.intake_receipt_sha256,baseline_modules_sha256:I.actual_parent.modules_sha256,baseline_pair_count:I.actual_parent.pairs,accepted_target_order:[root.module],accepted_targets:{[root.module]:{source_sha256:root.source.sha256,object_sha256:root.object.sha256,receipt_sha256:root.target_receipt.sha256}},accepted_pair_count:I.actual_parent.pairs+1,native_run_id:master.native_context.native_run_id,source_tree:I.current_source.tree,native_context_sha256:I.files.original_context.sha256,baseline_source_plan_sha256:I.actual_parent.source_plan_sha256,native_source_packet:{prefix:"native_source",manifest_sha256:I.files.native_source_manifest.sha256,manifest_bytes:I.files.native_source_manifest.bytes,bundle_sha256:nativeSource.bundle.sha256,bundle_bytes:nativeSource.bundle.bytes,delta_sha256:nativeSource.delta.sha256,delta_bytes:nativeSource.delta.bytes}});
  const resultText=json(result),resultPin=pin(resultText);
  const outer=clone(oldOuter);
  outer.schema="e8-seam-after-left624-original-results-intake-plan-v1";outer.branch=I.branch;outer.workflow_path=I.workflow;
  outer.runner.path=prefix+"/hosted_prefix_intake.py";
  outer.helpers.delta_content={path:prefix+"/restore_left624.py",sha256:I.files.transport.sha256,bytes:I.files.transport.bytes};
  outer.helpers.delta_parts={path:prefix+"/reassemble_left624.py",sha256:parentAssemblerPin.sha256,bytes:parentAssemblerPin.bytes};
  outer.helpers.result_content={path:prefix+"/intake_delta_content_transport_after622_v1.py",sha256:I.files.transport.sha256,bytes:I.files.transport.bytes};
  outer.helpers.result_parts={path:prefix+"/reassemble_seam_original.py",sha256:assemblerPin.sha256,bytes:assemblerPin.bytes};
  outer.helpers.historical_result_intake={path:prefix+"/intake_after_scalar_moving622_c458_history.py",sha256:I.files.historical_c458.sha256,bytes:I.files.historical_c458.bytes};
  outer.artifacts.delta={archive:{bytes:parentParts.original_member_bytes,sha256:parentParts.original_member_sha256},manifest_sha256:parentParts.pack_receipt_binding.producer_file_bindings["MANIFEST.json"].sha256,parts_manifest:{path:parentPartsDir+"/PARTS.json",sha256:I.files.parent_parts.sha256,bytes:I.files.parent_parts.bytes}};
  const originalFile={path:member.path,sha256:member.sha256,bytes:member.bytes,git_blob:member.git_blob};
  outer.artifacts.original_result={archive:{bytes:member.bytes,sha256:member.sha256},file:originalFile,outer_manifest:{path:I.original_prefix+"/original_archives/"+archive.artifact_id+"/PARTS.json",sha256:I.files.original_parts.sha256,bytes:I.files.original_parts.bytes},directory:{path:prefix+"/ORIGINAL_ARCHIVE_DIRECTORY.json",sha256:directoryPin.sha256,bytes:directoryPin.bytes}};
  Object.assign(outer.source,{commit:I.current_source.commit,tree:I.current_source.tree,bundle:{path:I.current_source.bundle.path,sha256:I.current_source.bundle.sha256,bytes:I.current_source.bundle.bytes},proof_plan_path:I.current_source.plan_path,proof_plan_sha256:I.files.source_plan.sha256,proof_plan_bytes:I.files.source_plan.bytes});
  outer.original_intake.controller_sha256=I.files.current_intake.sha256;
  outer.original_intake.plan={path:prefix+"/actual_parent/source_pins.json",sha256:I.files.left_plan.sha256,bytes:I.files.left_plan.bytes};
  outer.result_intake.controller_path=prefix+"/intake_after_scalar_moving622_reuse.py";
  outer.result_intake.plan={path:prefix+"/actual_result/source_pins.json",sha256:resultPin.sha256,bytes:resultPin.bytes};
  outer.accepted_parent=I.actual_parent;
  outer.expected_result={pairs:I.actual_parent.pairs+1,accepted_target_count:1,reused_existing_pair_count:I.actual_parent.pairs,parent_master_status:"failed",execution_sha256:I.files.original_master.sha256,gate_manifest_sha256:I.files.original_artifact_manifest.sha256,native_context_sha256:I.files.original_context.sha256,native_run_id:ap.native_run_id,accepted_endpoint_count:3,excluded_target_order:source.target_order.slice(1),unaccepted_objects:{}};
  outer.approvals={seam:{path:prefix+"/accepted_seam_root.json",sha256:I.files.root_seam.sha256,bytes:I.files.root_seam.bytes},left:{path:prefix+"/accepted_left_root.json",sha256:I.files.root_left.sha256,bytes:I.files.root_left.bytes}};
  const wr=edit("baseline_wrapper",text("baseline_wrapper"));
  wr.replace("fixed control namespace",oldPrefix,prefix);
  wr.replace("fixed workflow branch namespace",oldSlug,newSlug);
  wr.replace("accepted work directory","accepted623","accepted624");
  const WConstants={SCHEMA:outer.schema,SOURCE:I.current_source.commit,SOURCE_TREE:I.current_source.tree,SOURCE_PLAN_PATH:I.current_source.plan_path,SOURCE_PLAN_SHA:I.files.source_plan.sha256,SOURCE_PLAN_BYTES:I.files.source_plan.bytes,BUNDLE_SHA:I.current_source.bundle.sha256,BUNDLE_BYTES:I.current_source.bundle.bytes,PARENT_INTAKE:I.files.current_intake.sha256,INPUT_TRANSPORT:I.files.transport.sha256,RESULT_INTAKE:I.files.current_intake.sha256,ORIGINAL_RESULT_FILE:originalFile,PARENT:I.actual_parent,DELTA_ZIP:outer.artifacts.delta.archive,DELTA_ARCHIVE_PATH:parentParts.original_member_path,DELTA_MANIFEST:outer.artifacts.delta.manifest_sha256,HELPERS:outer.helpers,ARTIFACTS:{base:outer.artifacts.base,delta:outer.artifacts.delta},SOURCE_BINDING:outer.source,ORIGINAL_INTAKE:outer.original_intake,RESULT_CONTROL:Object.fromEntries(Object.entries(outer.result_intake).filter(([k])=>k!=="plan")),TARGET_COUNTS:source.target_counts,EXPECTED_RESULT:outer.expected_result,RESULT_ARTIFACT:outer.artifacts.original_result,APPROVALS:outer.approvals,TARGET_ORDER:source.target_order,ACCEPTED_TARGET_ORDER:[root.module],PARENT_ANCESTRY:parentReceipt.ancestry};
  for(const [k,v]of Object.entries(WConstants))wr.constant(k,v);
  const start=wr.source.indexOf("    left_approval = read_json("),end=wr.source.indexOf("    for item in ARTIFACTS.values():",start);
  if(start<0||end<start)throw Error("approval adapter bounds");
  const oldApproval=wr.source.slice(start,end);
  const approval=`    seam_approval = read_json(pinned(controls, APPROVALS["seam"]))
    left_approval = read_json(pinned(controls, APPROVALS["left"]))
    approved_targets = read_json(pinned(controls, p["result_intake"]["plan"]))["transport_artifact"]["accepted_targets"]
    need(set(approved_targets) == set(ACCEPTED_TARGET_ORDER) and
         approved_targets[ACCEPTED_TARGET_ORDER[0]] == {
             "source_sha256": seam_approval["source"]["sha256"],
             "object_sha256": seam_approval["object"]["sha256"],
             "receipt_sha256": seam_approval["target_receipt"]["sha256"]},
         "Accepted Seam source/object/receipt differs from original result plan")
    need(seam_approval["schema"] == ${py(root.schema)} and
         seam_approval["status"] == ${py(root.status)} and
         seam_approval["accepted_module_count"] == 1 and
         seam_approval["accepted_endpoint_count"] == 3 and
         seam_approval["module"] == ACCEPTED_TARGET_ORDER[0] and
         seam_approval["source"] == ${py(root.source)} and
         seam_approval["object"] == ${py(root.object)} and
         seam_approval["endpoints"] == ${py(root.endpoints)} and
         seam_approval["exact_header"] == ${py(root.exact_header)} and
         seam_approval["accepted_inputs"]["root"] == ${py(root.accepted_inputs.root)} and
         seam_approval["accepted_inputs"]["map"]["sha256"] == PARENT["modules_sha256"] and
         seam_approval["accepted_inputs"]["receipt"]["sha256"] == PARENT["intake_receipt_sha256"] and
         seam_approval["accepted_inputs"]["plan"]["sha256"] == PARENT["source_plan_sha256"] and
         seam_approval["accepted_inputs"]["required101"] == ${py(root.accepted_inputs.required101)} and
         seam_approval["native"] == ${py(root.native)} and
         seam_approval["master"]["sha256"] == EXPECTED_RESULT["execution_sha256"] and
         seam_approval["original_source_plan"]["sha256"] == SOURCE_PLAN_SHA and
         seam_approval["original_source_plan"]["bytes"] == SOURCE_PLAN_BYTES and
         seam_approval["target_receipt"] == ${py(root.target_receipt)} and
         seam_approval["strict_receipt"] == ${py(root.strict_receipt)} and
         seam_approval["replay_receipt"] == ${py(root.replay_receipt)} and
         seam_approval["imported_audit_receipt"] == ${py(root.imported_audit_receipt)} and
         seam_approval["standard_axioms"] == ${py(root.standard_axioms)} and
         seam_approval["scope"]["failed_Heads_accepted"] is False and
         seam_approval["scope"]["repaired_Heads_accepted"] is False and
         seam_approval["actions"]["recompilation"] == seam_approval["actions"]["replay"] == 0 and
         seam_approval["new_derived_input_map"] is None,
         "Exact accepted Seam prefix approval changed")
    need(left_approval["schema"] == ${py(left.schema)} and
         left_approval["status"] == ${py(left.status)} and
         left_approval["actual"]["count"] == PARENT["pairs"] == 624 and
         left_approval["actual"]["map"]["sha256"] == PARENT["modules_sha256"] and
         left_approval["actual"]["receipt"]["sha256"] == PARENT["intake_receipt_sha256"] and
         left_approval["actual"]["plan"]["sha256"] == PARENT["source_plan_sha256"] and
         left_approval["actual"]["complete_existing_records_unchanged"] == 623 and
         left_approval["actual"]["added_module"] == "P196.NeutralNineCap.EightBulkPhaseTwoSixLeftBoundaryPorts" and
         left_approval["actual"]["required101"] == seam_approval["accepted_inputs"]["required101"] and
         left_approval["verification"]["failed"] == 0 and
         left_approval["verification"]["all_original623_records_exact"] is True and
         left_approval["verification"]["current_accepted_LEFT_source_and_object_exact"] is True and
         left_approval["verification"]["required_accepted_closure_count"] == 101 and
         left_approval["verification"]["runtime_unchanged"] is True and
         left_approval["mathematical_credit"]["accepted_LEFT_rebuilds"] ==
             left_approval["mathematical_credit"]["accepted_LEFT_replays"] == 0,
         "Exact LEFT624 parent approval changed")
`;
  wr.replace("exact current root Seam and LEFT admission schema adapter",oldApproval,approval,1);
  for(const [label,old,value,count]of [
    ["original batch cardinality",'TARGET_COUNTS["modules"] == 3 and expected["accepted_endpoint_count"] == 5','TARGET_COUNTS["modules"] == 2 and expected["accepted_endpoint_count"] == 3',1],
    ["original required result helper bytes",'"bytes": 78898},\n         "Original LEFT/Seam/Heads batch control/input/profile mismatch")','"bytes": 89911},\n         "Original Seam/Heads batch control/input/profile mismatch")',1],
    ["result plan status",oldResult.status,result.status,1],
    ["original parent serial edge count",'actual["forest_ancestry"]["serial_native_edges"] == 1','actual["forest_ancestry"]["serial_native_edges"] == 2',1],
    ["original parent effective depth",'actual["forest_ancestry"]["maximum_effective_ancestry_depth"] == 17','actual["forest_ancestry"]["maximum_effective_ancestry_depth"] == 18',1],
    ["successor serial edge count",'ancestry["serial_native_edges"] == 2 and ancestry["maximum_effective_ancestry_depth"] == 18','ancestry["serial_native_edges"] == 3 and ancestry["maximum_effective_ancestry_depth"] == 19',1],
    ["copied Seam endpoint count",'len(core["endpoints"]) == 5','len(core["endpoints"]) == 3',1],
    ["failed original Heads receipt","9b4ba41961e7bdb0b0ddf03eb3f4062e6ebeb6ecbe6e788be0fe1e7298bdca43",I.failed_heads_receipt.sha256,1],
    ["observed native run",oldOuter.expected_result.native_run_id,outer.expected_result.native_run_id,1],
    ["successful restore status","EXACT_SOURCE_AND_CROP623_RESTORED","EXACT_SOURCE_AND_LEFT624_RESTORED",2],
    ["successful intake status","ORIGINAL_AFTER_CROP623_LEFT_PREFIX_INTAKE_PASS","ORIGINAL_AFTER_LEFT624_SEAM_PREFIX_INTAKE_PASS",2],
    ["restore phase command","restore623","restore624",1],
    ["historical parent import name","unchanged_original_crop623","unchanged_original_left624",1],
    ["parent recovered receipt label","original_crop623_recovered_invoked","original_left624_recovered_invoked",1],
    ["top-level description","Metadata-only accepted LEFT prefix continuation over exact Crop623.","Metadata-only accepted Seam prefix continuation over exact LEFT624.",1],
    ...["Exact Crop623 transport changed","Exact Crop623 parent validator changed","Exact Crop623 source plan changed","Exact Crop623 source mismatch","Exact Crop623 parent validation mismatch","Exact Crop623 inherited forest changed","Preserve previous Crop623 reconstruction","Complete accepted Crop623 records changed"].map(x=>["fixed parent description: "+x,x,x.replace("Crop623","LEFT624"),1]),
    ["exact batch description","Exact one-target LEFT prefix from the original three-target batch is required","Exact one-target Seam prefix from the original two-target batch is required",1],
    ["failed master description","Original failed master with accepted LEFT prefix is required","Original failed master with accepted Seam prefix is required",1],
    ["native batch description","Original observed LEFT/Seam/Heads run identity changed","Original observed Seam/Heads run identity changed",1],
    ["prefix proof description","Original passed LEFT prefix changed","Original passed Seam prefix changed",1],
    ["prefix output description","Original accepted LEFT prefix scope changed","Original accepted Seam prefix scope changed",1],
    ["prefix provenance description","Accepted LEFT source/object/prefix provenance changed","Accepted Seam source/object/prefix provenance changed",1],
    ["excluded original description","Failed Seam and unreached Heads exclusions changed","Failed original Heads exclusion changed",1],
    ["failed original description","Original failed Seam evidence changed","Original failed Heads evidence changed",1]
  ])wr.replace(label,old,value,count);
  const wrapperText=wr.finish(),wrapperPin=pin(wrapperText);
  outer.runner.sha256=wrapperPin.sha256;outer.runner.bytes=wrapperPin.bytes;
  const outerText=json(outer),outerPin=pin(outerText);
  const wf=edit("baseline_workflow",text("baseline_workflow"));
  const marker="          sparse-checkout: |\n",sf=wf.source.indexOf(marker),se=wf.source.indexOf("          sparse-checkout-cone-mode: false",sf);
  if(sf<0||se<sf)throw Error("workflow sparse block");
  const oldSparse=wf.source.slice(sf,se),oldPaths=oldSparse.slice(marker.length).trimEnd().split("\n").map(x=>x.trim().replace(/^\//,""));
  const oldDelta=oldOuter.artifacts.delta.parts_manifest.path.slice(0,oldOuter.artifacts.delta.parts_manifest.path.lastIndexOf("/"));
  const oldOrig=oldOuter.source.bundle.path.split("/original_output/")[0];
  const names={"accepted_crop_root.json":"accepted_left_root.json","accepted_left_root.json":"accepted_seam_root.json","restore_crop623.py":"restore_left624.py","reassemble_crop623.py":"reassemble_left624.py","reassemble_left_original.py":"reassemble_seam_original.py"};
  let inserted=false;const runtimePaths=[];
  for(const path of oldPaths){
    if(path.startsWith(oldDelta+"/")){
      if(!inserted){runtimePaths.push(parentPartsDir+"/PARTS.json",...parentParts.parts.map(x=>x.path));inserted=true;}
    }else if(path==="reports/research/EightCropClockAfter622Intake01/52045473043/original_output/packed/PACK_RECEIPT.json")runtimePaths.push(parentParts.original_member_path.replace(/intake_delta_content\.zip$/,"PACK_RECEIPT.json"));
    else if(path===oldOuter.workflow_path)runtimePaths.push(I.workflow);
    else if(path.startsWith(oldPrefix+"/")){const rest=path.slice(oldPrefix.length+1);runtimePaths.push(prefix+"/"+(names[rest]||rest));}
    else if(path.startsWith(oldOrig+"/"))runtimePaths.push(path.replace(oldOrig,I.original_prefix).replace("/original_archives/18006780921/","/original_archives/"+archive.artifact_id+"/"));
    else runtimePaths.push(path);
  }
  if(!inserted||new Set(runtimePaths).size!==runtimePaths.length)throw Error("runtime sparse set");
  const newSparse=marker+runtimePaths.map(x=>"            /"+x+"\n").join("");
  wf.replace("complete exact runtime checkout",oldSparse,newSparse,1);
  wf.replace("workflow branch and work namespace",oldSlug,newSlug);
  wf.replace("workflow control namespace",oldPrefix,prefix);
  wf.replace("workflow complete original namespace",oldOrig,I.original_prefix);
  wf.replace("workflow wrapper plan hash",pin(text("baseline_outer")).sha256,outerPin.sha256,1);
  wf.replace("workflow original parts artifact","18006780921",String(archive.artifact_id),1);
  wf.replace("workflow original parts manifest hash",oldOuter.artifacts.original_result.outer_manifest.sha256,I.files.original_parts.sha256,1);
  wf.replace("workflow original directory hash",oldOuter.artifacts.original_result.directory.sha256,directoryPin.sha256,1);
  wf.replace("workflow original assembler path","reassemble_left_original.py","reassemble_seam_original.py",2);
  wf.replace("workflow reconstruction receipt","left-original-reconstruction.json","seam-original-reconstruction.json",1);
  wf.replace("workflow accepted work directory","accepted623","accepted624",2);
  wf.replace("workflow title","E8 accepted LEFT prefix metadata intake over Crop623","E8 accepted Seam prefix metadata intake over LEFT624",1);
  wf.replace("workflow original reconstruction title","Reconstruct saved LEFT original and exact result member","Reconstruct saved Seam original and exact result member",1);
  wf.replace("workflow parent restoration title","Restore the exact accepted Crop623 forest and source bundle","Restore the exact accepted LEFT624 forest and source bundle",1);
  wf.replace("workflow accepted prefix title","Validate the accepted LEFT prefix from the failed original batch","Validate the accepted Seam prefix from the failed original batch",1);
  wf.replace("workflow native no-retry receipt field","original_left_native_retried=False","original_seam_native_retried=False",1);
  const workflowText=wf.finish(),workflowPin=pin(workflowText);
  const jsonDerivations=[];
  for(const [role,old,newObj]of [["baseline_outer",oldOuter,outer],["baseline_result",oldResult,result],["baseline_directory",oldDirectory,directory]]){
    const keys=[...new Set([...Object.keys(old),...Object.keys(newObj)])];
    jsonDerivations.push({role,before:pin(text(role)),after:pin(json(newObj)),groups:keys.filter(k=>JSON.stringify(old[k])!==JSON.stringify(newObj[k])).map(k=>({root:k,old:old[k],new:newObj[k]}))});
  }
  return {schema:"p196.e8-seam-after-left624-intake01-generated-controls.v1",texts:{directory:directoryText,parent_assembler:parentAssemblerText,assembler:assemblerText,result_plan:resultText,wrapper:wrapperText,outer_plan:outerText,workflow:workflowText},pins:{directory:directoryPin,parent_assembler:parentAssemblerPin,assembler:assemblerPin,result_plan:resultPin,wrapper:wrapperPin,outer_plan:outerPin,workflow:workflowPin},text_derivations:transitions,json_derivations:jsonDerivations,approval_adapter:{old:oldApproval,new:approval},runtime_paths:runtimePaths,scope:{actual_output:{run:null,receipt:null,modules:null,packed_transport:null},new_theorem_count:0,accepted_modules:1,accepted_endpoints:3,retained_existing_records:624,new_expected_pairs:625,excluded:source.target_order.slice(1),accepted_proof_rebuilds:0,accepted_proof_replays:0,original_requests:0,opaque_reads:0,reference_writes:0}};
}