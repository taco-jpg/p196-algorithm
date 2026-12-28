function buildLeftIntake(){
const G=eval(load("n2_GSource"));
const clone=x=>JSON.parse(JSON.stringify(x));
const py=x=>x===null?"None":typeof x==="boolean"?(x?"True":"False"):typeof x==="string"?JSON.stringify(x):Array.isArray(x)?"["+x.map(py).join(", ")+"]":typeof x==="object"?"{"+Object.entries(x).map(([k,v])=>JSON.stringify(k)+": "+py(v)).join(", ")+"}":String(x);
const objects={},inverses={};
function editor(role,original){let current=original;const groups=[];
 function edit(label,before,after,want){if(before===after)return;let pos=[],start=0,i;
  while((i=current.indexOf(before,start))!==-1){pos.push(i);start=i+before.length;}
  if(!pos.length||(want!==undefined&&pos.length!==want))throw Error(role+" "+label+" occurrence "+pos.length);
  const prior=current;current=current.split(before).join(after);
  groups.push({index:groups.length,label,before,after,count:pos.length,positions_before_utf16:pos,positions_after_utf16:pos.map((p,j)=>p+j*(after.length-before.length)),before_pin:G.textPin(prior),after_pin:G.textPin(current)});
 }
 function constant(name,value){const match=current.match(new RegExp("^"+name+" = .*?$","m"));if(!match)throw Error("Missing "+name);edit("fixed "+name,match[0],name+" = "+py(value),1);}
 function done(){let restored=current;for(const g of [...groups].reverse()){for(const p of [...g.positions_after_utf16].reverse()){if(restored.slice(p,p+g.after.length)!==g.after)throw Error("Reverse region");restored=restored.slice(0,p)+g.before+restored.slice(p+g.after.length);}if(G.textPin(restored).git_blob!==g.before_pin.git_blob)throw Error("Reverse step");}if(restored!==original)throw Error("Whole inverse");const out={text:current,pin:G.textPin(current)};objects[role]=out;inverses[role]={baseline:G.textPin(original),current:out.pin,groups,forward_reverse_exact:true};return out;}
 return{edit,constant,done,get:()=>current};
}
const input=load("leftintake_BuildInput"),old=load("leftintake_BaselineOuterPlan").value;
const src=load("leftintake_ActualSourcePlan").value,freeze=load("leftintake_ActualFreeze").value;
const root=load("leftintake_RootLeftAcceptance").value,transport=load("leftintake_ActualTransport").value;
const prefix=input.original_subtree.path;
const oldCP="research/ci/e8_four_edge_after_crop623_intake01_v1";
const cp="research/ci/e8_left_after_crop623_intake01_v1";
const oldIdentity="e8-four-edge-after-crop623-intake01",identity="e8-left-after-crop623-intake01";
const oldPrefix="reports/research/EightBoundarySixCrop623Native03/52156462208";
const directory=load("leftintake_NewDirectory");
const member=directory.value.selected_member;
objects.directory=directory;
const ae=editor("assembler",load("leftintake_BaselineAssembler").text);
for(const [label,before,after] of [
 ["data SHA", "f1fed0937bbd1e898f5f3606ac8883501ba33c2f1298acb79dee49999384cf53",input.archive.sha256],
 ["data bytes","113054732",String(input.archive.bytes)],
 ["parts SHA","b3f0f1eabc31d783712cfde922d2b93aea00895ecf4cea19a6fdd29f3cab5bdd",input.outer_parts.sha256],
 ["parts bytes","9179",String(input.outer_parts.bytes)],
 ["original prefix",oldPrefix,prefix],["artifact ID","17995018342",String(input.archive.id)],
 ["control prefix",oldCP,cp],["directory SHA","d52489c3f6f40b5d04679dadb44211f55fea056118d8be5a9d3d495946d56998",directory.pin.sha256],
 ["directory bytes","654392",String(directory.pin.bytes)],
 ["inner SHA","7cc0cf1a5d220dac5af92da65954aaf9b3495b9e801551731207935792932172",member.sha256],
 ["inner bytes","27479478",String(member.bytes)],["inner Git","d73a0572ae038989fad32a129629a10b55b4bd3e",member.git_blob],
 ["inner CRC","915102304",String(member.crc32)],["inner compressed bytes","27125327",String(member.compressed_bytes)],
 ["directory schema","e8-four-edge-saved-original-archive-directory-v1","e8-left-saved-original-archive-directory-v1"],
 ["observed member count","1967",String(input.archive.members)],["observed expanded bytes","297670069",String(input.archive.expanded_bytes)]
])ae.edit(label,before,after);
const assembler=ae.done();
function transformStrings(v){if(typeof v==="string")return v.split(oldCP).join(cp).split(oldIdentity).join(identity).split(oldPrefix).join(prefix).split("reassemble_four_edge_original.py").join("reassemble_left_original.py").split("accepted_four_edge_root.json").join("accepted_left_root.json");if(Array.isArray(v))return v.map(transformStrings);if(v&&typeof v==="object")return Object.fromEntries(Object.entries(v).map(([k,x])=>[k,transformStrings(x)]));return v;}
const outer=transformStrings(clone(old));
outer.schema="e8-left-after-crop623-original-results-intake-plan-v1";
outer.source={base_commit:freeze.bundle_base,base_tree:old.source.base_tree,commit:freeze.source_commit,tree:freeze.source_tree,bundle:{path:prefix+"/original_output/result_packet/native_source/native_source.bundle",sha256:freeze.bundle.sha256,bytes:freeze.bundle.bytes},proof_plan_path:freeze.source_plan.path,proof_plan_sha256:freeze.source_plan.sha256,proof_plan_bytes:freeze.source_plan.bytes};
outer.helpers.result_parts={path:cp+"/reassemble_left_original.py",sha256:assembler.pin.sha256,bytes:assembler.pin.bytes};
outer.artifacts.original_result={archive:{bytes:member.bytes,sha256:member.sha256},file:{path:member.published_path,sha256:member.sha256,bytes:member.bytes,git_blob:member.git_blob},outer_manifest:{path:prefix+"/original_archives/"+input.archive.id+"/PARTS.json",sha256:input.outer_parts.sha256,bytes:input.outer_parts.bytes},directory:{path:cp+"/ORIGINAL_ARCHIVE_DIRECTORY.json",sha256:directory.pin.sha256,bytes:directory.pin.bytes}};
outer.expected_result={pairs:624,accepted_target_count:1,reused_existing_pair_count:623,parent_master_status:"failed",execution_sha256:transport.execution_sha256,gate_manifest_sha256:transport.gate_manifest_sha256,native_context_sha256:transport.native_context_sha256,native_run_id:transport.native_run_id,accepted_endpoint_count:5,excluded_target_order:src.target_order.slice(1),unaccepted_objects:{}};
outer.approvals={left:{path:cp+"/accepted_left_root.json",sha256:input.current_root_acceptance.sha256,bytes:input.current_root_acceptance.bytes},crop:transformStrings(old.approvals.crop)};
const result=clone(load("leftintake_BaselineResultPlan").value);
result.status="ORIGINAL_LEFT_PASSED_PREFIX_FROM_FAILED_NATIVE_BATCH_INPUT_PLAN";
result.transport_artifact=clone(transport);
const resultText=JSON.stringify(result,null,2)+"\n";
objects.result_plan={text:resultText,value:result,pin:G.textPin(resultText)};
outer.result_intake.plan={path:cp+"/actual_result/source_pins.json",sha256:objects.result_plan.pin.sha256,bytes:objects.result_plan.pin.bytes};
const we=editor("wrapper",load("leftintake_BaselineWrapper").text);
we.edit("fixed control directory",oldCP,cp);
we.edit("fixed branch and workflow identity",oldIdentity,identity);
we.edit("fixed plan schema","e8-four-edge-after-crop623-original-results-intake-plan-v1",outer.schema);
const constants={SOURCE:freeze.source_commit,SOURCE_TREE:freeze.source_tree,SOURCE_PLAN_PATH:freeze.source_plan.path,SOURCE_PLAN_SHA:freeze.source_plan.sha256,SOURCE_PLAN_BYTES:freeze.source_plan.bytes,BUNDLE_SHA:freeze.bundle.sha256,BUNDLE_BYTES:freeze.bundle.bytes,ORIGINAL_RESULT_FILE:outer.artifacts.original_result.file,HELPERS:outer.helpers,SOURCE_BINDING:outer.source,ORIGINAL_INTAKE:outer.original_intake,RESULT_CONTROL:Object.fromEntries(Object.entries(outer.result_intake).filter(([k])=>k!=="plan")),TARGET_COUNTS:src.target_counts,EXPECTED_RESULT:outer.expected_result,RESULT_ARTIFACT:outer.artifacts.original_result,APPROVALS:outer.approvals,TARGET_ORDER:src.target_order,ACCEPTED_TARGET_ORDER:[root.module]};
for(const [name,value]of Object.entries(constants))we.constant(name,value);
const gs=we.get().indexOf('    four_edge_approval = ');
const ge=we.get().indexOf('    need(crop_approval["schema"]',gs);
if(gs<0||ge<gs)throw Error("Root approval region");
const guard='    left_approval = read_json(pinned(controls, APPROVALS["left"]))\n'+
'    crop_approval = read_json(pinned(controls, APPROVALS["crop"]))\n'+
'    approved_targets = read_json(pinned(controls, p["result_intake"]["plan"]))["transport_artifact"]["accepted_targets"]\n'+
'    need(set(approved_targets) == set(ACCEPTED_TARGET_ORDER) and\n'+
'         approved_targets[ACCEPTED_TARGET_ORDER[0]] == {\n'+
'             "source_sha256": left_approval["source"]["sha256"],\n'+
'             "object_sha256": left_approval["object"]["sha256"],\n'+
'             "receipt_sha256": left_approval["target_receipt"]["sha256"]},\n'+
'         "Accepted LEFT source/object/receipt differs from original result plan")\n'+
'    need(left_approval["schema"] == "p196.e8.left-native01.root-accepted-prefix-v1" and\n'+
'         left_approval["status"] == "ACCEPTED_EXACT_PASSED_PREFIX_ONE_MODULE_FIVE_ENDPOINTS" and\n'+
'         left_approval["accepted_module_count"] == 1 and\n'+
'         left_approval["accepted_endpoint_count"] == 5 and\n'+
'         left_approval["module"] == ACCEPTED_TARGET_ORDER[0] and\n'+
'         left_approval["endpoints"] == '+py(root.endpoints)+' and\n'+
'         [item["name"] for item in left_approval["exact_public_types"]] == left_approval["endpoints"] and\n'+
'         left_approval["accepted_inputs"]["kind"] == "EXACT_ACCEPTED_CROP623_WITH_ORIGINAL100_REQUIRED_CLOSURE" and\n'+
'         left_approval["accepted_inputs"]["native_input_contract"] == PARENT and\n'+
'         left_approval["accepted_inputs"]["parent_map"]["sha256"] == PARENT["modules_sha256"] and\n'+
'         left_approval["accepted_inputs"]["parent_receipt"]["sha256"] == PARENT["intake_receipt_sha256"] and\n'+
'         left_approval["accepted_inputs"]["parent_plan"]["sha256"] == PARENT["source_plan_sha256"] and\n'+
'         left_approval["accepted_inputs"]["required_project_suppliers"] == 100 and\n'+
'         left_approval["accepted_inputs"]["all_reused_records"] == 623 and\n'+
'         left_approval["accepted_inputs"]["verified_import_bindings_count"] == 623 and\n'+
'         left_approval["accepted_inputs"]["new_compilation"] is False and\n'+
'         left_approval["accepted_inputs"]["new_replay"] is False and\n'+
'         left_approval["producer"] == '+py(root.producer)+' and\n'+
'         left_approval["actual_unpushed_source"]["commit"] == SOURCE and\n'+
'         left_approval["actual_unpushed_source"]["tree"] == SOURCE_TREE and\n'+
'         left_approval["actual_unpushed_source"]["storage"] == "LOCAL_TO_ORIGINAL_RUN_NEVER_GET" and\n'+
'         left_approval["master"]["sha256"] == EXPECTED_RESULT["execution_sha256"] and\n'+
'         left_approval["compiler"]["sha256"] == RESULT_PLAN_CONTROL["runtime"]["compiler_sha256"] and\n'+
'         left_approval["checker"]["sha256"] == RESULT_PLAN_CONTROL["runtime"]["checker_sha256"] and\n'+
'         left_approval["checker"]["commit"] == RESULT_PLAN_CONTROL["runtime"]["checker_commit"] and\n'+
'         left_approval["strict_object_and_replayed_object_identical"] is True and\n'+
'         left_approval["source_and_object_unchanged"] is True and\n'+
'         left_approval["standard_axioms"] == ["propext", "Classical.choice", "Quot.sound"] and\n'+
'         left_approval["strict_receipt"]["sha256"] == '+py(root.strict_receipt.sha256)+' and\n'+
'         left_approval["replay_receipt"]["sha256"] == '+py(root.replay_receipt.sha256)+' and\n'+
'         left_approval["imported_audit_receipt"]["sha256"] == '+py(root.imported_audit_receipt.sha256)+' and\n'+
'         left_approval["excluded"] == '+py(root.excluded)+' and\n'+
'         left_approval["new_derived_input_map"] is None,\n'+
'         "Exact accepted LEFT prefix approval changed")\n';
we.edit("exact root LEFT acceptance schema adapter",we.get().slice(gs,ge),guard,1);
we.edit("original target and accepted endpoint counts",'TARGET_COUNTS["modules"] == 6 and expected["accepted_endpoint_count"] == 2','TARGET_COUNTS["modules"] == 3 and expected["accepted_endpoint_count"] == 5',1);
we.edit("original cohort diagnostic","Exact one-target FourEdge prefix from the original six-target batch is required","Exact one-target LEFT prefix from the original three-target batch is required",1);
we.edit("actual run identity","e8-native-fixed-crop623-boundarysix03-52156462208",transport.native_run_id);
we.edit("accepted endpoint count",'len(core["endpoints"]) == 2','len(core["endpoints"]) == 5',1);
we.edit("original failed successor receipt","7b959c905073ab8c918f8f7689f12caf708ab3c8e53ae52ae40cbac67467c580",input.failed_target_receipt.sha256,1);
we.edit("failed successor label","Original failed LEFT evidence changed","Original failed Seam evidence changed",1);
we.edit("excluded successor label","Failed LEFT and unreached target exclusions changed","Failed Seam and unreached Heads exclusions changed",1);
we.edit("original cohort label","Original Boundary03", "Original LEFT/Seam/Heads");
we.edit("original run diagnostic","Original observed Boundary03", "Original observed LEFT/Seam/Heads");
we.edit("accepted-prefix labels","FourEdge","LEFT");
we.edit("accepted-prefix receipt statuses","FOUR_EDGE","LEFT");
const wrapper=we.done();
outer.runner={path:cp+"/hosted_prefix_intake.py",sha256:wrapper.pin.sha256,bytes:wrapper.pin.bytes};
const outerText=JSON.stringify(outer,null,2)+"\n";objects.outer_plan={text:outerText,value:outer,pin:G.textPin(outerText)};
const wf=editor("workflow",load("leftintake_BaselineWorkflow").text);
for(const [label,before,after]of [
 ["control directory",oldCP,cp],["workflow and branch identity",oldIdentity,identity],
 ["saved original prefix",oldPrefix,prefix],["saved original artifact","17995018342",String(input.archive.id)],
 ["saved original assembler name","reassemble_four_edge_original.py","reassemble_left_original.py"],
 ["approval file","accepted_four_edge_root.json","accepted_left_root.json"],
 ["plan SHA",load("leftintake_BaselineOuterPlan").pin.sha256,objects.outer_plan.pin.sha256],
 ["wrapper SHA",load("leftintake_BaselineWrapper").pin.sha256,wrapper.pin.sha256],
 ["assembler SHA",load("leftintake_BaselineAssembler").pin.sha256,assembler.pin.sha256],
 ["parts SHA","b3f0f1eabc31d783712cfde922d2b93aea00895ecf4cea19a6fdd29f3cab5bdd",input.outer_parts.sha256],
 ["directory SHA",load("leftintake_BaselineDirectory").pin.sha256,directory.pin.sha256],
 ["accepted prefix labels","FourEdge","LEFT"],["accepted receipt label","FOUR_EDGE","LEFT"],
 ["original retry field","original_four_edge_native_retried","original_left_native_retried"],
 ["reconstruction receipt label","four-edge-original-reconstruction.json","left-original-reconstruction.json"]
]){if(wf.get().includes(before))wf.edit(label,before,after);}
for(const [name,oldSize,newSize]of [["wrapper",load("leftintake_BaselineWrapper").pin.bytes,wrapper.pin.bytes],["assembler",load("leftintake_BaselineAssembler").pin.bytes,assembler.pin.bytes],["directory",load("leftintake_BaselineDirectory").pin.bytes,directory.pin.bytes]])if(wf.get().includes(String(oldSize)))wf.edit(name+" bytes",String(oldSize),String(newSize));
wf.done();
for(const [role,before,after]of [["outer_plan",old,outer],["result_plan",load("leftintake_BaselineResultPlan").value,result],["directory",load("leftintake_BaselineDirectory").value,directory.value]]){
 const roots=Object.keys({...before,...after}).filter(k=>JSON.stringify(before[k])!==JSON.stringify(after[k])).map(k=>({key:k,before:before[k],after:after[k]}));
 const restored=clone(after);for(const r of roots)restored[r.key]=r.before;
 if(JSON.stringify(restored)!==JSON.stringify(before))throw Error("JSON inverse "+role);
 inverses[role]={baseline:load("leftintake_"+({outer_plan:"BaselineOuterPlan",result_plan:"BaselineResultPlan",directory:"BaselineDirectory"}[role])).pin,current:objects[role].pin,roots,forward_reverse_exact:true};
}
return{objects,inverses,control_directory:cp,workflow_path:".github/workflows/research-"+identity+".yml",branch:"research/"+identity,checkpoint:"research/checkpoints/e8-left-after-crop623-intake01-v1"};
}