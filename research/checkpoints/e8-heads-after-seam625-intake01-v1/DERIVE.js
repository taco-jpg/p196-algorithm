(function(I,G){
const C=JSON.parse(I.config),old=JSON.parse(I.baseline_outer),D=JSON.parse(I.directory),clone=x=>JSON.parse(JSON.stringify(x)),J=x=>JSON.stringify(x,null,2)+"\n";
const py=x=>x===null?"None":x===true?"True":x===false?"False":typeof x==="string"?JSON.stringify(x):typeof x==="number"?String(x):Array.isArray(x)?"["+x.map(py).join(", ")+"]":"{"+Object.entries(x).map(([k,v])=>py(k)+": "+py(v)).join(", ")+"}";
const results={}, inverse={schema:"p196.e8.heads-after-seam625-intake01-recorded-span-inverse.v1",basis:C.baseline,files:{}};
function edit(role,text){
 const groups=[];
 function splice(start,end,after,label){const before=text.slice(start,end);if(before===after)return;
 const prior=G.textPin(text);text=text.slice(0,start)+after+text.slice(end);groups.push({label,start_utf16:start,before_end_utf16:end,after_end_utf16:start+after.length,before,after,before_file:prior,after_file:G.textPin(text)});}
 function rep(before,after,label,count){if(before===after)return;const positions=[];let n=0;while((n=text.indexOf(before,n))>=0){positions.push(n);n+=before.length;}if(!positions.length||(count!==undefined&&positions.length!==count))throw Error(role+" missing/count "+label+" "+positions.length);for(let i=positions.length-1;i>=0;i--)splice(positions[i],positions[i]+before.length,after,label+"#"+i);}
 function line(name,value,spacing=" = "){const m=text.match(new RegExp("^"+name+"\\s*=.*$","m"));if(!m)throw Error(role+" no constant "+name);splice(m.index,m.index+m[0].length,name+spacing+py(value),"constant:"+name);}
 function region(start,end,after,label){let a=text.indexOf(start),b=text.indexOf(end,a);if(a<0||b<0)throw Error("Region "+role+" "+label);splice(a,b,after,label);}
 function inFunction(name,before,after,label){const a=text.indexOf("def "+name+"("),next=text.indexOf("\ndef ",a+1),b=next<0?text.length:next;const segment=text.slice(a,b),p=segment.indexOf(before);if(p<0||segment.indexOf(before,p+before.length)>=0)throw Error("Function patch "+role+" "+name+" "+label);splice(a+p,a+p+before.length,after,label);}
 return {rep,line,region,inFunction,finish(){let reversed=text;for(const g of [...groups].reverse()){if(reversed.slice(g.start_utf16,g.after_end_utf16)!==g.after)throw Error("Reverse span "+role);reversed=reversed.slice(0,g.start_utf16)+g.before+reversed.slice(g.after_end_utf16);}if(reversed!==I["baseline_"+role])throw Error("Reverse whole "+role);inverse.files[role]={baseline:G.textPin(reversed),current:G.textPin(text),groups};results[role]=text;return text;}};
}
const resultPlan=clone(C.result_plan),resultPlanText=J(resultPlan),resultPin=G.textPin(resultPlanText);
results.result_plan=resultPlanText;
const oldParts=JSON.parse(I.original_parts_manifest),delta=JSON.parse(I.delta_parts_manifest);
let E=edit("parts",I.baseline_parts);
for(const [name,value] of Object.entries({ARCHIVE_SHA:C.original_directory_shape.archive_sha256,ARCHIVE_BYTES:C.original_directory_shape.archive_bytes,MANIFEST_SHA:C.original_parts.sha256,MANIFEST_BYTES:C.original_parts.bytes,PARTS_DIR:C.original_parts_path.replace(/\/PARTS\.json$/,""),DIRECTORY_REL:C.ci+"/ORIGINAL_ARCHIVE_DIRECTORY.json",DIRECTORY_SHA:C.original_directory.sha256,DIRECTORY_BYTES:C.original_directory.bytes,MEMBER_SHA:C.original_file.sha256,MEMBER_BYTES:C.original_file.bytes,MEMBER_GIT:C.original_file.git_blob,MEMBER_CRC:C.original_directory_shape.member.crc32,MEMBER_COMPRESSED:C.original_directory_shape.member.compressed_bytes,MEMBER_REL:C.original_file.path}))E.line(name,value,"=");
E.rep("18024723114",String(C.original_directory_shape.artifact_id),"fixed artifact",2);
E.rep("e8-seam-saved-original-archive-directory-v1",D.schema,"directory schema",1);
E.rep("1926",String(C.original_directory_shape.member_count),"fixed member count",3);
E.rep("295737621",String(C.original_directory_shape.expanded_bytes),"fixed expanded bytes",3);
E.finish();
E=edit("delta_parts",I.baseline_delta_parts);
for(const [name,value] of Object.entries({ZIP_SHA:C.delta.archive.sha256,ZIP_BYTES:C.delta.archive.bytes,ZIP_GIT_BLOB:C.delta.git_blob,MANIFEST_SHA:C.delta.parts.sha256,MANIFEST_BYTES:C.delta.parts.bytes,PARTS_DIR:C.delta.parts_path.replace(/\/PARTS\.json$/,""),ARCHIVE_REL:C.delta.archive_path}))E.line(name,value,"=");
E.rep("18014335175",String(C.delta.artifact_id),"fixed artifact",1);
E.rep("2942657104",String(C.delta.original_crc32),"fixed crc",1);
E.rep("==66","=="+C.delta.part_count,"fixed part count",1);
E.rep("original_parts=66","original_parts="+C.delta.part_count,"fixed reported part count",1);
E.finish();
const bind=(path,p)=>({path,sha256:p.sha256,bytes:p.bytes}),partsPin=G.textPin(results.parts),deltaPartsPin=G.textPin(results.delta_parts);
const helpers=clone(old.helpers);
helpers.delta_content=bind(C.ci+"/restore_seam625.py",C.controls.transport);
helpers.delta_parts=bind(C.ci+"/reassemble_seam625.py",deltaPartsPin);
helpers.result_content=bind(C.ci+"/intake_delta_content_transport_after622_v1.py",C.controls.transport);
helpers.result_parts=bind(C.ci+"/reassemble_heads_original.py",partsPin);
helpers.historical_result_intake=bind(C.ci+"/intake_after_scalar_moving622_c458_history.py",C.controls.historical_c458);
helpers.prior_result_intake=bind(C.ci+"/intake_after_scalar_moving622_df79_history.py",C.controls.historical_df79);
const artifacts={base:clone(old.artifacts.base),delta:{archive:C.delta.archive,manifest_sha256:C.delta.manifest_sha256,parts_manifest:bind(C.delta.parts_path,C.delta.parts)}};
const originalArtifact={archive:{bytes:C.original_file.bytes,sha256:C.original_file.sha256},file:C.original_file,outer_manifest:bind(C.original_parts_path,C.original_parts),directory:bind(C.ci+"/ORIGINAL_ARCHIVE_DIRECTORY.json",C.original_directory)};
const approvals={heads:bind(C.ci+"/accepted_heads_root.json",C.accepted_heads.root),seam:bind(C.ci+"/accepted_seam_root.json",C.approved_input.root)};
const originalIntake={controller_sha256:C.controls.validator.sha256,legacy_sha256:old.original_intake.legacy_sha256,plan:bind(C.ci+"/actual_parent/source_pins.json",C.approved_input.plan),utility_sha256:old.original_intake.utility_sha256};
const resultControl={controller_path:C.ci+"/intake_after_scalar_moving622_reuse.py",controller_sha256:C.controls.validator.sha256,controller_bytes:C.controls.validator.bytes,utility_sha256:old.result_intake.utility_sha256,legacy_sha256:old.result_intake.legacy_sha256};
const planControl=Object.fromEntries(Object.entries(resultPlan).filter(([k])=>!["status","transport_artifact"].includes(k)));
E=edit("wrapper",I.baseline_wrapper);
E.rep("e8_seam_after_left624_intake02_v1",C.ci.split("/").pop(),"control namespace");
E.rep("e8-seam-after-left624-intake02",C.branch.split("/").pop(),"branch namespace");
E.rep("accepted624","accepted625","actual parent scratch");
E.rep("Metadata-only accepted Seam prefix continuation over exact LEFT624. No proof is invoked.","Metadata-only accepted Heads continuation over exact Seam625. No proof is invoked.","description",1);
const constants={BRANCH:C.branch,WORKFLOW:C.workflow,SCHEMA:"e8-heads-after-seam625-original-results-intake-plan-v1",SOURCE:C.source.commit,SOURCE_TREE:C.source.tree,SOURCE_PLAN_PATH:C.source.proof_plan_path,SOURCE_PLAN_SHA:C.source.proof_plan_sha256,SOURCE_PLAN_BYTES:C.source.proof_plan_bytes,BUNDLE_SHA:C.source.bundle.sha256,BUNDLE_BYTES:C.source.bundle.bytes,PARENT_INTAKE:C.controls.validator.sha256,INPUT_TRANSPORT:C.controls.transport.sha256,RESULT_INTAKE:C.controls.validator.sha256,CURRENT_RESULT_INTAKE:C.controls.validator.sha256,CURRENT_RESULT_INTAKE_PATH:resultControl.controller_path,OUTPUT_TRANSPORT:C.controls.transport.sha256,CONTROL_PREFIX:C.ci,ORIGINAL_RESULT_FILE:C.original_file,PARENT:C.approved_input.parent,DELTA_ZIP:C.delta.archive,DELTA_ARCHIVE_PATH:C.delta.archive_path,DELTA_MANIFEST:C.delta.manifest_sha256,HELPERS:helpers,ARTIFACTS:artifacts,SOURCE_BINDING:C.source,ORIGINAL_INTAKE:originalIntake,RESULT_CONTROL:resultControl,RESULT_PLAN_CONTROL:planControl,TARGET_COUNTS:{modules:1,restoration_modules:0,new_proof_modules:1,literal_data_modules:0,printed_endpoints:3,restored_endpoints:0,new_endpoints:3},EXPECTED_RESULT:C.expected_result,RESULT_ARTIFACT:originalArtifact,APPROVALS:approvals,TARGET_ORDER:[C.accepted_heads.module],ACCEPTED_TARGET_ORDER:[C.accepted_heads.module],PARENT_ANCESTRY:C.approved_input.ancestry};
for(const [name,value] of Object.entries(constants))E.line(name,value);
E.rep("DEADLINE = None","EXPECTED_HEADS_APPROVAL_FIELDS = "+py(C.accepted_heads.expected_fields)+"\nEXPECTED_SEAM_APPROVAL_FIELDS = "+py(C.approved_input.expected_fields)+"\nEXPECTED_ADDED_RECORD = "+py(C.accepted_heads.expected_added_record_if_validation_passes)+"\nDEADLINE = None","exact accepted original approval fields",1);
const approvalBlock='    heads_approval = read_json(pinned(controls, APPROVALS["heads"]))\n'+
'    seam_approval = read_json(pinned(controls, APPROVALS["seam"]))\n'+
'    approved_targets = read_json(pinned(controls, p["result_intake"]["plan"]))["transport_artifact"]["accepted_targets"]\n'+
'    need(set(approved_targets) == set(ACCEPTED_TARGET_ORDER) and\n'+
'         approved_targets[ACCEPTED_TARGET_ORDER[0]] == {\n'+
'             "source_sha256": heads_approval["source"]["sha256"],\n'+
'             "object_sha256": heads_approval["object"]["sha256"],\n'+
'             "receipt_sha256": heads_approval["target"]["sha256"]},\n'+
'         "Accepted Heads source/object/receipt differs from original result plan")\n'+
'    need({key: heads_approval[key] for key in EXPECTED_HEADS_APPROVAL_FIELDS} == EXPECTED_HEADS_APPROVAL_FIELDS,\n'+
'         "Exact accepted Heads original source/object/types/receipts approval changed")\n'+
'    need({key: seam_approval[key] for key in EXPECTED_SEAM_APPROVAL_FIELDS} == EXPECTED_SEAM_APPROVAL_FIELDS,\n'+
'         "Exact actual Seam625 full parent approval changed")\n'+
'    need(heads_approval["module"] == ACCEPTED_TARGET_ORDER[0] and\n'+
'         heads_approval["accepted_modules"] == 1 and heads_approval["accepted_endpoints"] == 3 and\n'+
'         heads_approval["master"]["sha256"] == EXPECTED_RESULT["execution_sha256"] and\n'+
'         heads_approval["source_plan"]["sha256"] == SOURCE_PLAN_SHA and\n'+
'         heads_approval["source_plan"]["bytes"] == SOURCE_PLAN_BYTES and\n'+
'         heads_approval["accepted_input_map"] == seam_approval["actual"]["map"] and\n'+
'         heads_approval["required102"] == seam_approval["actual"]["required102"] and\n'+
'         seam_approval["actual"]["pairs"] == PARENT["pairs"] == 625 and\n'+
'         seam_approval["actual"]["map"]["sha256"] == PARENT["modules_sha256"] and\n'+
'         seam_approval["actual"]["receipt"]["sha256"] == PARENT["intake_receipt_sha256"] and\n'+
'         seam_approval["actual"]["plan"]["sha256"] == PARENT["source_plan_sha256"] and\n'+
'         seam_approval["ancestry"] == PARENT_ANCESTRY and\n'+
'         heads_approval["accepted_inputs_recompiled"] is False and\n'+
'         heads_approval["accepted_inputs_replayed"] is False and\n'+
'         heads_approval["root_compiler_calls"] == heads_approval["root_replay_calls"] == 0 and\n'+
'         heads_approval["runtime_successor_map"] is None,\n'+
'         "Exact original Heads and actual Seam625 compatibility changed")\n';
E.region('    seam_approval = read_json(pinned(controls, APPROVALS["seam"]))\n','    for item in ARTIFACTS.values():\n',approvalBlock,"common accepted Heads and Seam625 approval predicates");
E.inFunction("result_contract",'TARGET_COUNTS["modules"] == 2','TARGET_COUNTS["modules"] == 1',"single target count");
E.inFunction("result_contract",'"Exact one-target Seam prefix from the original two-target batch is required"','"Exact one-target accepted Heads native batch is required"',"target scope label");
E.inFunction("result_contract",'need(expected["parent_master_status"] == "failed", "Original failed master with accepted Seam prefix is required")','need(expected["parent_master_status"] == "passed", "Original successful Heads master is required")',"successful original master");
E.inFunction("result_contract",'"e8-native-fixed-carry624-seam_heads-52231191277"',py(C.expected_result.native_run_id),"actual original run");
E.inFunction("exact_native_bundle",'"bytes": 89911','"bytes": 100759',"actual original validator bytes");
E.inFunction("intake_plan",'"ORIGINAL_SEAM_PASSED_PREFIX_FROM_FAILED_NATIVE_BATCH_INPUT_PLAN"',py(resultPlan.status),"actual original plan status");
E.inFunction("original_recovered",'["serial_native_edges"] == 2','["serial_native_edges"] == 3',"parent serial edges");
E.inFunction("original_recovered",'["maximum_effective_ancestry_depth"] == 18','["maximum_effective_ancestry_depth"] == 19',"parent depth");
E.inFunction("actual_intake",'ancestry["serial_native_edges"] == 3 and ancestry["maximum_effective_ancestry_depth"] == 19','ancestry["serial_native_edges"] == 4 and ancestry["maximum_effective_ancestry_depth"] == 20',"successor ancestry");
E.inFunction("actual_intake",'    failed = regular(out, "proof_basis/target-1.json")\n    need(sha(failed) == "3bf1760dbeb0653eee21f8c6af7fefec25a90153c283a645c2a09c9aaa6d2a73" and\n         read_json(failed)["status"] == "failed", "Original failed Heads evidence changed")',
'    need(core == EXPECTED_ADDED_RECORD, "Complete original Heads source/object/provenance record changed")\n    accepted_receipt = regular(out, "proof_basis/target-0.json")\n    need(sha(accepted_receipt) == accepted["receipt_sha256"] and\n         read_json(accepted_receipt)["status"] == "passed", "Original accepted Heads evidence changed")',"original complete accepted target evidence");
const labels=[
["Exact LEFT624","Exact Seam625"],["accepted LEFT624","accepted Seam625"],["previous LEFT624","previous Seam625"],["unchanged_original_left624","unchanged_original_seam625"],['"restore624"','"restore625"'],
["EXACT_SOURCE_AND_LEFT624_RESTORED","EXACT_SOURCE_AND_SEAM625_RESTORED"],["original_left624_recovered_invoked","original_seam625_recovered_invoked"],
["ORIGINAL_AFTER_LEFT624_SEAM_PREFIX_INTAKE_PASS","ORIGINAL_AFTER_SEAM625_HEADS_INTAKE_PASS"],
["Original accepted Seam prefix scope changed","Original accepted Heads scope changed"],
["Failed original Heads exclusion changed","Exact single-target original scope changed"],
["Accepted Seam source/object/prefix provenance changed","Accepted Heads source/object/provenance changed"],
["Original observed Seam/Heads run identity changed","Original observed Heads run identity changed"],
["Original Seam/Heads batch control/input/profile mismatch","Original Heads batch control/input/profile mismatch"],
["Original passed Seam prefix changed","Original passed Heads target changed"]
];
for(const [before,after] of labels)E.rep(before,after,"label:"+before);
E.finish();
const outer=clone(old);
outer.schema=constants.SCHEMA;outer.branch=C.branch;outer.workflow_path=C.workflow;outer.runner=bind(C.ci+"/hosted_prefix_intake.py",G.textPin(results.wrapper));
outer.helpers=helpers;outer.artifacts={...artifacts,original_result:originalArtifact};outer.source=C.source;outer.original_intake=originalIntake;outer.result_intake={...resultControl,plan:bind(C.ci+"/actual_result/source_pins.json",resultPin)};outer.accepted_parent=C.approved_input.parent;outer.expected_result=C.expected_result;outer.approvals=approvals;results.outer=J(outer);
inverse.files.outer={baseline:G.textPin(I.baseline_outer),current:G.textPin(results.outer),groups:[{label:"exact JSON binding derivative",start_utf16:0,before_end_utf16:I.baseline_outer.length,after_end_utf16:results.outer.length,before:I.baseline_outer,after:results.outer}]};
inverse.files.result_plan={baseline:G.textPin(I.baseline_result_plan),current:resultPin,groups:[{label:"status and original transport artifact",start_utf16:0,before_end_utf16:I.baseline_result_plan.length,after_end_utf16:results.result_plan.length,before:I.baseline_result_plan,after:results.result_plan}]};
E=edit("workflow",I.baseline_workflow);
E.rep("e8_seam_after_left624_intake02_v1",C.ci.split("/").pop(),"control namespace");
E.rep("e8-seam-after-left624-intake02",C.branch.split("/").pop(),"branch namespace");
E.rep("reassemble_seam_original.py","reassemble_heads_original.py","original helper alias");
E.rep("reassemble_left624.py","reassemble_seam625.py","parent helper alias");
E.rep("restore_left624.py","restore_seam625.py","parent transport alias");
E.rep("accepted_seam_root.json","accepted_heads_root.json","accepted theorem approval filename");
E.rep("accepted_left_root.json","accepted_seam_root.json","actual parent approval filename");
E.rep("accepted624","accepted625","actual parent scratch");
E.rep("original_seam_native_retried","original_heads_native_retried","original producer retry field",1);

E.rep(G.textPin(I.baseline_outer).sha256,G.textPin(results.outer).sha256,"outer plan digest",1);
const oldNativePrefix="reports/research/EightSeamHeadsLEFT624Native01/52231191277",newNativePrefix=C.original_file.path.split("/original_output/")[0];
E.rep(oldNativePrefix,newNativePrefix,"original native prefix");
E.rep("18024723114",String(C.original_directory_shape.artifact_id),"saved original artifact");
E.rep(old.artifacts.original_result.outer_manifest.sha256,C.original_parts.sha256,"saved original parts manifest");
E.rep(old.artifacts.original_result.directory.sha256,C.original_directory.sha256,"saved original directory");
E.rep("E8 accepted Seam prefix metadata intake over LEFT624","E8 accepted Heads metadata intake over Seam625","workflow title",1);
E.rep("Reconstruct saved Seam original and exact result member","Reconstruct saved Heads original and exact result member","reconstruction title",1);
E.rep("Restore the exact accepted LEFT624 forest and source bundle","Restore the exact accepted Seam625 forest and source bundle","restore title",1);
E.rep("Validate the accepted Seam prefix from the failed original batch","Validate the accepted Heads target from its successful original batch","intake title",1);
E.rep("seam-original-reconstruction.json","heads-original-reconstruction.json","reconstruction receipt",1);
const rawPaths=I.baseline_workflow.match(/          sparse-checkout: \|\n([\s\S]*?)          sparse-checkout-cone-mode/)[1].trim().split("\n").map(x=>x.trim().replace(/^\//,""));
const oldDeltaDir=old.artifacts.delta.parts_manifest.path.replace(/\/PARTS\.json$/,""),oldOrigDir=old.artifacts.original_result.outer_manifest.path.replace(/\/PARTS\.json$/,"");
const oldCI=old.runner.path.replace(/\/hosted_prefix_intake\.py$/,"");
function translated(p){return p.replace(old.workflow_path,C.workflow).replace(old.source.bundle.path,C.source.bundle.path).replace(old.artifacts.delta.parts_manifest.path.replace("original_member_parts/18014335175/packed/intake_delta_content.zip/PARTS.json","original_output/packed/PACK_RECEIPT.json"),C.delta.pack_receipt_path).replace(oldNativePrefix,newNativePrefix).replace(oldCI,C.ci).replace("accepted_seam_root.json","accepted_heads_root.json").replace("accepted_left_root.json","accepted_seam_root.json").replace("reassemble_seam_original.py","reassemble_heads_original.py").replace("reassemble_left624.py","reassemble_seam625.py").replace("restore_left624.py","restore_seam625.py");}
const paths=[];let hadDelta=false,hadOriginal=false;
for(const p of rawPaths){if(p.startsWith(oldDeltaDir+"/")){if(!hadDelta){paths.push(C.delta.parts_path,...delta.parts.map(x=>x.path));hadDelta=true;}continue;}
 if(p.startsWith(oldOrigDir+"/")){if(!hadOriginal){paths.push(C.original_parts_path,...oldParts.parts.map(x=>x.path));hadOriginal=true;}continue;}
 paths.push(translated(p));
}
if(!hadDelta||!hadOriginal||paths.length!==new Set(paths).size)throw Error("Sparse path derivation");
const currentSparse="          sparse-checkout: |\n"+paths.map(p=>"            /"+p+"\n").join("");
E.region("          sparse-checkout: |\n","          sparse-checkout-cone-mode",currentSparse,"complete direct sparse paths");
E.finish();
results.directory=I.directory;results.paths=paths;
results.control_values={helpers,artifacts:{...artifacts,original_result:originalArtifact},original_intake:originalIntake,result_control:resultControl,result_plan_control:planControl,approvals,expected_added_record:C.accepted_heads.expected_added_record_if_validation_passes};
results.inverse=inverse;
return results;
})