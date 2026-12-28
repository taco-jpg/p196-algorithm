function deriveFoundationIntake(){
 const q="pg_foundation_crop624_intake01_",G=eval(load("RootGitObjectIntegrityUtilitiesSource")),clone=x=>JSON.parse(JSON.stringify(x));
 const c=load(q+"config"),tp=load(q+"current_transport"),dir=load(q+"current_directory"),parts=load(q+"current_parts"),ap=load(q+"Foundation_acceptance"),proof=load(q+"proof_plan"),oldPlan=load(q+"baseline_outer").json,oldCP="research/ci/e8_four_edge_after_crop623_intake01_v1";
 const py=x=>x===null?"None":typeof x==="boolean"?(x?"True":"False"):Array.isArray(x)?"["+x.map(py).join(", ")+"]":typeof x==="object"?"{"+Object.entries(x).map(([k,v])=>JSON.stringify(k)+": "+py(v)).join(", ")+"}":JSON.stringify(x);
 function edit(initial){let s=initial,groups=[];return {get text(){return s},groups,replace(label,old,value,expected){if(old===value)return;let offsets=[],at=0;while((at=s.indexOf(old,at))>=0){offsets.push(at);at+=old.length}if(!old||offsets.length!==(expected??offsets.length)||!offsets.length)throw Error(label+" count "+offsets.length);groups.push({label,old,new:value,occurrences:offsets.length,sequential_offsets_utf16:offsets});s=s.split(old).join(value)},assign(name,value){const line=s.match(new RegExp("^"+name+" = .*","m"));if(!line)throw Error(name);this.replace(name,line[0],name+" = "+py(value),1)}}}
 function verify(old,nw,groups){let x=old;for(const g of groups){const a=[];let p=0;while((p=x.indexOf(g.old,p))>=0){a.push(p);p+=g.old.length}if(JSON.stringify(a)!==JSON.stringify(g.sequential_offsets_utf16))throw Error("offset "+g.label);x=x.split(g.old).join(g.new)}if(x!==nw)throw Error("forward");for(const g of [...groups].reverse()){for(const at of [...g.sequential_offsets_utf16].reverse()){let delta=0;for(const before of g.sequential_offsets_utf16)if(before<at)delta+=g.new.length-g.old.length;const pos=at+delta;if(x.slice(pos,pos+g.new.length)!==g.new)throw Error("reverse "+g.label);x=x.slice(0,pos)+g.old+x.slice(pos+g.new.length)}}if(x!==old)throw Error("inverse");}
 const a=edit(load(q+"baseline_assembler").text),d=load(q+"original_directory").json;
 const pairs=[
 ["f1fed0937bbd1e898f5f3606ac8883501ba33c2f1298acb79dee49999384cf53",d.archive_sha256],
 ["113054732",String(d.archive_bytes)],["b3f0f1eabc31d783712cfde922d2b93aea00895ecf4cea19a6fdd29f3cab5bdd",parts.pin.sha256],["MANIFEST_BYTES=9179","MANIFEST_BYTES="+parts.pin.bytes],
 ["reports/research/EightBoundarySixCrop623Native03/52156462208",c.prefix],
 ["17995018342",String(c.artifact)],[oldCP,c.control],["d52489c3f6f40b5d04679dadb44211f55fea056118d8be5a9d3d495946d56998",dir.pin.sha256],["DIRECTORY_BYTES=654392","DIRECTORY_BYTES="+dir.pin.bytes],
 ["7cc0cf1a5d220dac5af92da65954aaf9b3495b9e801551731207935792932172",c.file.sha256],["27479478",String(c.file.bytes)],["d73a0572ae038989fad32a129629a10b55b4bd3e",c.file.git_blob],["915102304",String(c.member.crc32)],["27125327",String(c.member.compressed_bytes)],
 ["e8-four-edge-saved-original-archive-directory-v1","e8-foundation-saved-original-archive-directory-v1"],["1967",String(d.member_count)],["297670069",String(d.expanded_bytes)]];
 pairs.forEach(([old,nw],i)=>a.replace("fixed original "+i,old,nw));
 const assembler={text:a.text,pin:G.textPin(a.text)};verify(load(q+"baseline_assembler").text,assembler.text,a.groups);store(q+"assembler",assembler);
 const outer=clone(oldPlan);outer.schema="e8-foundation-after-crop623-original-results-intake-plan-v1";outer.branch=c.branch;outer.workflow_path=c.workflow;
 const swap=x=>JSON.parse(JSON.stringify(x).split(oldCP).join(c.control).split("reassemble_four_edge_original.py").join("reassemble_foundation_original.py"));
 outer.helpers=swap(outer.helpers);outer.helpers.result_parts={path:c.control+"/reassemble_foundation_original.py",sha256:assembler.pin.sha256,bytes:assembler.pin.bytes};
 outer.artifacts.original_result={archive:{bytes:c.file.bytes,sha256:c.file.sha256},file:c.file,outer_manifest:{path:c.prefix+"/original_archives/"+c.artifact+"/PARTS.json",sha256:parts.pin.sha256,bytes:parts.pin.bytes},directory:{path:c.control+"/ORIGINAL_ARCHIVE_DIRECTORY.json",sha256:dir.pin.sha256,bytes:dir.pin.bytes}};
 outer.source={base_commit:oldPlan.source.base_commit,base_tree:oldPlan.source.base_tree,commit:c.source,tree:c.source_tree,bundle:c.bundle,proof_plan_path:"research/ci/e8_prefix_certificate_recovery/seven_fifteen_three_crop62302_source_pins.json",proof_plan_sha256:proof.pin.sha256,proof_plan_bytes:proof.pin.bytes};
 outer.original_intake=swap(outer.original_intake);outer.result_intake=swap(outer.result_intake);
 outer.result_intake.plan={path:c.control+"/actual_result/source_pins.json",sha256:load(q+"result_plan").pin.sha256,bytes:load(q+"result_plan").pin.bytes};
 outer.expected_result={...outer.expected_result,execution_sha256:tp.json.execution_sha256,gate_manifest_sha256:tp.json.gate_manifest_sha256,native_context_sha256:tp.json.native_context_sha256,native_run_id:tp.json.native_run_id,accepted_endpoint_count:1,excluded_target_order:proof.json.target_order.slice(1)};
 outer.approvals={foundation:{path:c.control+"/accepted_foundation_root.json",sha256:ap.pin.sha256,bytes:ap.pin.bytes},crop:swap(outer.approvals.crop)};
 const w=edit(load(q+"baseline_wrapper").text);
 const assignments={BRANCH:c.branch,WORKFLOW:c.workflow,SCHEMA:outer.schema,SOURCE:c.source,SOURCE_TREE:c.source_tree,SOURCE_PLAN_PATH:outer.source.proof_plan_path,SOURCE_PLAN_SHA:proof.pin.sha256,SOURCE_PLAN_BYTES:proof.pin.bytes,BUNDLE_SHA:c.bundle.sha256,BUNDLE_BYTES:c.bundle.bytes,CURRENT_RESULT_INTAKE_PATH:outer.result_intake.controller_path,CONTROL_PREFIX:c.control,ORIGINAL_RESULT_FILE:c.file,HELPERS:outer.helpers,SOURCE_BINDING:outer.source,ORIGINAL_INTAKE:outer.original_intake,RESULT_CONTROL:Object.fromEntries(Object.entries(outer.result_intake).filter(([k])=>k!=="plan")),TARGET_COUNTS:proof.json.target_counts,EXPECTED_RESULT:outer.expected_result,RESULT_ARTIFACT:outer.artifacts.original_result,APPROVALS:outer.approvals,TARGET_ORDER:proof.json.target_order,ACCEPTED_TARGET_ORDER:tp.json.accepted_target_order};
 for(const [name,v]of Object.entries(assignments))w.assign(name,v);
 const start=w.text.indexOf("    four_edge_approval = "),end=w.text.indexOf("    need(crop_approval[",start),oldBlock=w.text.slice(start,end);
 if(start<0||end<=start)throw Error("acceptance adapter bounds");
 const block=[
 '    foundation_approval = read_json(pinned(controls, APPROVALS["foundation"]))',
 '    crop_approval = read_json(pinned(controls, APPROVALS["crop"]))',
 '    approved_targets = read_json(pinned(controls, p["result_intake"]["plan"]))["transport_artifact"]["accepted_targets"]',
 '    need(set(approved_targets) == set(ACCEPTED_TARGET_ORDER) and',
 '         approved_targets[ACCEPTED_TARGET_ORDER[0]] == {',
 '             "source_sha256": foundation_approval["source"]["sha256"],',
 '             "object_sha256": foundation_approval["object"]["sha256"],',
 '             "receipt_sha256": foundation_approval["target_receipt"]["sha256"]},',
 '         "Accepted Foundation source/object/receipt differs from original result plan")',
 '    need(foundation_approval["schema"] == "p196.e8.seven-eight-foundation.native02.root-acceptance.v1" and',
 '         foundation_approval["status"] == "ACCEPTED_EXACT_PASSED_PREFIX_ONE_MODULE_ONE_ENDPOINT" and',
 '         foundation_approval["accepted_module_count"] == 1 and',
 '         foundation_approval["accepted_endpoint_count"] == 1 and',
 '         foundation_approval["module"] == ACCEPTED_TARGET_ORDER[0] and',
 '         foundation_approval["endpoint"] == '+py(ap.json.endpoint)+' and',
 '         foundation_approval["accepted_inputs"]["kind"] == "EXACT_ORIGINAL622_PLUS_ACCEPTED_CROP" and',
 '         foundation_approval["accepted_inputs"]["pairs"] == PARENT["pairs"] and',
 '         foundation_approval["accepted_inputs"]["required_project_suppliers"] == 101 and',
 '         foundation_approval["accepted_inputs"]["map"]["sha256"] == PARENT["modules_sha256"] and',
 '         foundation_approval["accepted_inputs"]["receipt"]["sha256"] == PARENT["intake_receipt_sha256"] and',
 '         foundation_approval["accepted_inputs"]["plan"]["sha256"] == PARENT["source_plan_sha256"] and',
 '         foundation_approval["producer"] == '+py(ap.json.producer)+' and',
 '         foundation_approval["strict_receipt"] == '+py(ap.json.strict_receipt)+' and',
 '         foundation_approval["replay_receipt"] == '+py(ap.json.replay_receipt)+' and',
 '         foundation_approval["imported_audit_receipt"] == '+py(ap.json.imported_audit_receipt)+' and',
 '         foundation_approval["standard_axioms"] == '+py(ap.json.standard_axioms)+' and',
 '         foundation_approval["strict_object_and_replayed_object_identical"] is True and',
 '         foundation_approval["source_and_object_unchanged"] is True and',
 '         foundation_approval["overall_master"] == "FAILED" and',
 '         foundation_approval["excluded_failed_module"] == TARGET_ORDER[1] and',
 '         foundation_approval["excluded_unrun_module"] == TARGET_ORDER[2] and',
 '         foundation_approval["new_derived_input_map"] is None and',
 '         all(item["pass"] is True for item in foundation_approval["root_adoption_checks"]),',
 '         "Exact accepted Foundation prefix approval changed")',
 ''].join("\n");
 w.replace("exact Foundation acceptance schema adapter",oldBlock,block,1);
 w.replace("three original targets one accepted endpoint",'TARGET_COUNTS["modules"] == 6 and expected["accepted_endpoint_count"] == 2','TARGET_COUNTS["modules"] == 3 and expected["accepted_endpoint_count"] == 1',1);
 w.replace("one accepted endpoint record",'len(core["endpoints"]) == 2','len(core["endpoints"]) == 1',1);
 w.replace("exact failed PostSeven receipt","7b959c905073ab8c918f8f7689f12caf708ab3c8e53ae52ae40cbac67467c580","dc8f726101fb13f4806908258adfe65a094886f96b87ff202f090be1e0d2c7cc",1);
 const literals=[
 ["e8-four-edge-after-crop623-intake01","e8-foundation-after-crop623-intake01"],
 ["e8-native-fixed-crop623-boundarysix03-52156462208",tp.json.native_run_id],
 ["ORIGINAL_FOUR_EDGE_PASSED_PREFIX_FROM_FAILED_NATIVE_BATCH_INPUT_PLAN",load(q+"result_plan").json.status],
 ["ORIGINAL_AFTER_CROP623_FOUR_EDGE_PREFIX_INTAKE_PASS","ORIGINAL_AFTER_CROP623_FOUNDATION_PREFIX_INTAKE_PASS"],
 ["FourEdge","Foundation"],["six-target","three-target"],["Boundary03","C3native02"],["Failed LEFT and unreached target exclusions changed","Failed PostSeven and unreached LateFifteen exclusions changed"],["Original failed LEFT evidence changed","Original failed PostSeven evidence changed"]];
 literals.forEach(([old,nw],i)=>w.replace("fixed label "+i,old,nw));
 verify(load(q+"baseline_wrapper").text,w.text,w.groups);const wrapper={text:w.text,pin:G.textPin(w.text)};store(q+"wrapper",wrapper);
 outer.runner={path:c.control+"/hosted_prefix_intake.py",sha256:wrapper.pin.sha256,bytes:wrapper.pin.bytes};
 const outerText=JSON.stringify(outer,null,2)+"\n",outerPin=G.textPin(outerText);store(q+"outer",{json:outer,text:outerText,pin:outerPin});
 const f=edit(load(q+"baseline_workflow").text);
 const wfPairs=[
 ["e8-four-edge-after-crop623-intake01","e8-foundation-after-crop623-intake01"],
 [oldCP,c.control],["FourEdge","Foundation"],["reassemble_four_edge_original.py","reassemble_foundation_original.py"],["accepted_four_edge_root.json","accepted_foundation_root.json"],["original_four_edge_native_retried","original_foundation_native_retried"],["four-edge-original-reconstruction","foundation-original-reconstruction"],
 ["reports/research/EightBoundarySixCrop623Native03/52156462208",c.prefix],["17995018342",String(c.artifact)],["b3f0f1eabc31d783712cfde922d2b93aea00895ecf4cea19a6fdd29f3cab5bdd",parts.pin.sha256],["d52489c3f6f40b5d04679dadb44211f55fea056118d8be5a9d3d495946d56998",dir.pin.sha256],[load(q+"baseline_outer").pin.sha256,outerPin.sha256]];
 wfPairs.forEach(([old,nw],i)=>f.replace("workflow fixed binding "+i,old,nw));
 verify(load(q+"baseline_workflow").text,f.text,f.groups);store(q+"workflow",{text:f.text,pin:G.textPin(f.text)});
 const jsonRoots=(a,b)=>Object.keys({...a,...b}).filter(k=>JSON.stringify(a[k])!==JSON.stringify(b[k])).map(k=>({key:k,old:a[k],new:b[k]}));
 const inverse={schema:"p196.e8-foundation-crop624.exact-control-inverse.v1",offset_convention:"UTF-16 offsets within the text immediately before each ordered group; inverse reconstructs each group in reverse",wrapper:{baseline:load(q+"baseline_wrapper").pin,current:wrapper.pin,groups:w.groups},assembler:{baseline:load(q+"baseline_assembler").pin,current:assembler.pin,groups:a.groups},workflow:{baseline:load(q+"baseline_workflow").pin,current:load(q+"workflow").pin,groups:f.groups},json:{outer:jsonRoots(oldPlan,outer),result_plan:jsonRoots(load(q+"baseline_result_plan").json,load(q+"result_plan").json),directory:jsonRoots(load(q+"baseline_directory").json,dir.json)},forward_and_reverse:true,semantic_delta:"The exact Foundation root-acceptance schema replaces the FourEdge root schema. Other changes are original identities, target cardinalities and labels. Historical helper selection, fixed parent validation and resource algorithms stay unchanged."};
 store(q+"inverse",{json:inverse,text:JSON.stringify(inverse,null,2)+"\n",pin:G.textPin(JSON.stringify(inverse,null,2)+"\n")});
 return {wrapper:wrapper.pin,outer:outerPin,workflow:load(q+"workflow").pin,assembler:assembler.pin,groups:{wrapper:w.groups.length,workflow:f.groups.length,assembler:a.groups.length,json:Object.fromEntries(Object.entries(inverse.json).map(([k,v])=>[k,v.length]))}};
}
