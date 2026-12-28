function deriveHeadsControls(I, textPin) {
 const C=I.config,M=I.metadata,P=I.pins,clone=x=>JSON.parse(JSON.stringify(x));
 const py=v=>v===null?"None":typeof v==="boolean"?(v?"True":"False"):typeof v==="string"?JSON.stringify(v):Array.isArray(v)?"["+v.map(py).join(", ")+"]":typeof v==="object"?"{"+Object.entries(v).map(([k,x])=>JSON.stringify(k)+": "+py(x)).join(", ")+"}":String(v);
 function transformer(input){let text=input;const groups=[];return {all(label,before,after,expected){if(before===after)return;if(!before)throw Error("empty edit");const points=[];let i=0;while((i=text.indexOf(before,i))>=0){points.push(i);i+=before.length;}if(!points.length||(expected!==undefined&&points.length!==expected))throw Error("literal count "+label+" "+points.length);const g={label,before,after,occurrences:points.map((p,j)=>({before_start_utf16:p,after_start_utf16:p+j*(after.length-before.length)}))};for(let j=points.length-1;j>=0;j--)text=text.slice(0,points[j])+after+text.slice(points[j]+before.length);groups.push(g);},assignment(name,value){const re=new RegExp("^"+name+" = [^\\n]*","m"),m=text.match(re);if(!m)throw Error("assignment "+name);this.all("fixed global "+name,m[0],name+" = "+py(value),1);},get text(){return text;},get groups(){return groups;}};}
 const ap=I.parts, ar=transformer(I.baseline_assembler);
 const A=[
 ["archive digest","c50593c360b572637715b3a6009968d7b9808f6214204ca9479416e56afb206d",ap.original_member_sha256],
 ["archive bytes","276737673",String(ap.original_member_bytes)],
 ["archive Git identity","4bd9a80af37902d4e2dad19d26ef547b5d71c163",ap.original_member_git_blob_sha],
 ["parts manifest digest","0aa29f3a461e997ede4ec6ab1d559a5933c894a1b04b903f10ab16778580bf7e",P.actual_parts.sha256],
 ["parts manifest bytes","28751",String(P.actual_parts.bytes)],
 ["archive member directory","reports/research/EightLeftAfterCrop623Intake01/52199351870",C.original_graft.path],
 ["artifact ID","18014335175",String(ap.artifact_id)],
 ["CRC32","2942657104",String(ap.original_crc32)],
 ["part count","==66","=="+ap.parts.length],
 ["receipt part count","original_parts=66","original_parts="+ap.parts.length]];
 for(const [label,b,a]of A)ar.all(label,b,a);
 const assembler=ar.text,assemblerPin=textPin(assembler),outer=clone(I.baseline_outer);
 outer.schema="e8-heads-source02-seam625-source-prepare-plan-v1";outer.branch=C.branch;outer.workflow_path=C.workflow;
 outer.helpers.delta_parts={path:C.controls+"/reassemble_seam625.py",sha256:assemblerPin.sha256,bytes:assemblerPin.bytes};
 outer.helpers.delta_content={path:C.controls+"/restore_seam625.py",sha256:P.current_transport.sha256,bytes:P.current_transport.bytes};
 outer.artifacts.delta={archive:{bytes:ap.original_member_bytes,sha256:ap.original_member_sha256},manifest_sha256:I.parts_receipt.delta_manifest_sha256,
 parts_manifest:{path:ap.parts[0].path.slice(0,ap.parts[0].path.lastIndexOf("/"))+"/PARTS.json",sha256:P.actual_parts.sha256,bytes:P.actual_parts.bytes},
 logical_archive_path:ap.original_member_path};
 outer.original_intake={...outer.original_intake,plan:{path:C.controls+"/fixed_input/SEAM625_SOURCE_PINS.json",sha256:P.actual_plan.sha256,bytes:P.actual_plan.bytes},controller_sha256:P.current_validator.sha256};
 outer.accepted_input=I.accepted;outer.staging=M.staging;
 const tr=transformer(I.baseline_driver);
 const globals={BRANCH:C.branch,WORKFLOW:C.workflow,SCHEMA:outer.schema,PARTITION_TRANSPORT:P.current_transport.sha256,INTAKE_PLAN_SHA:P.actual_plan.sha256,
 DELTA_ZIP:outer.artifacts.delta.archive,DELTA_MANIFEST:outer.artifacts.delta.manifest_sha256,HELPERS:outer.helpers,ARTIFACTS:outer.artifacts,
 ORIGINAL_INTAKE:outer.original_intake,C11:C.controls,ACCEPTED:I.accepted,STATIC_INPUTS:M.staging.static_inputs,INPUT_CHECKPOINT:C.checkpoint,STAGING:M.staging,BUNDLE_BINDINGS:M.bundleBindings,
 NEW_PLAN:C.source_plan_path,EVIDENCE_PREFIX:C.evidence_prefix,LOCAL_BRANCH:C.local_branch,COHORT_ID:C.cohort_id,TARGET_ORDER:[C.target],TARGET_BINDINGS:{[C.target]:M.targetBinding},EXPECTED_COUNTS:M.plan.target_counts,EXPECTED_SCOPE:M.scope,INPUT_VALIDATOR_SHA:P.current_validator.sha256,INPUT_PLAN_VALUE:I.actual_plan,NATIVE_RESULT_INTAKE:M.plan.required_result_intake,SOURCE_CONTROL_BINDINGS:M.controls};
 for(const [k,v]of Object.entries(globals))tr.assignment(k,v);
 const replace=(text,pairs)=>{for(const [a,b]of pairs){if(!text.includes(a))throw Error("missing body literal "+a);text=text.split(a).join(b);}return text;};
 const commonPairs=[["accepted_left624","accepted_seam625"],["LEFT624","Seam625"]];
 const funcs=Object.fromEntries(I.definitions.filter(d=>d.name===d.qualified_name).map(d=>[d.name,d.body]));
 const replacements={
 common:replace(funcs.common,[...commonPairs,["e8-seam-heads-left624-checkout","e8-heads-source02-seam625-checkout"],["len(SOURCE_CONTROL_BINDINGS) == 8","len(SOURCE_CONTROL_BINDINGS) == 9"],['len({item["path"] for item in SOURCE_CONTROL_BINDINGS}) == 8','len({item["path"] for item in SOURCE_CONTROL_BINDINGS}) == 9']]),
 intake_plan:replace(funcs.intake_plan,[["LEFT624","Seam625"],["ORIGINAL_LEFT_PASSED_PREFIX_FROM_FAILED_NATIVE_BATCH_INPUT_PLAN","ORIGINAL_SEAM_PASSED_PREFIX_FROM_FAILED_NATIVE_BATCH_INPUT_PLAN"]]),
 original_recovered:replace(funcs.original_recovered,[["LEFT624","Seam625"],["unchanged_df79_left624_original_contexts","current10d_seam625_original_contexts"],['len(recovered["modules"]) == 624','len(recovered["modules"]) == 625'],["original623_and_accepted_LEFT_contexts_preserved","original624_and_accepted_Seam_contexts_preserved"]]),
 restore:replace(funcs.restore,[...commonPairs,['"--accepted-pairs", "624"','"--accepted-pairs", "625"'],["unchanged_df79_recovered_invoked","current10d_recovered_invoked"],["restore_crop623","restore_seam625"]]),
 accepted_metadata:replace(funcs.accepted_metadata,[...commonPairs,["len(modules) == 624","len(modules) == 625"],['receipt["reused_existing_pair_count"] == 623','receipt["reused_existing_pair_count"] == 624'],["2823da5ca10d4a1da4fe42231075fb9f7a9dbcc71bac1d8d304e574ad01b1d42",I.admission.parent.receipt.sha256],["original623 plus accepted LEFT-only","original624 plus accepted Seam-only"]]),
 validate_static:replace(funcs.validate_static,[["e8-seam-heads-left624-hosted-static-input-files-v1","e8-heads-source02-seam625-hosted-static-input-files-v1"],['len(manifest["bundle_files"]) == 19','len(manifest["bundle_files"]) == 17']]),
 build_actual_specification:replace(funcs.build_actual_specification,[["Exact 19-input","Exact 17-input"]]),
 validate_primitive_plan:I.validator_body,
 prepare:replace(funcs.prepare,[...commonPairs,["SEAM_HEADS_Seam625","HEADS_SOURCE02_SEAM625"],["e8-seam-heads-left624-source-staging-review-v1","e8-heads-source02-seam625-source-staging-review-v1"],['len({name for name, _ in prepared}) == 22','len({name for name, _ in prepared}) == 20'],['STAGING["fresh_write_count"] == 30','STAGING["fresh_write_count"] == 29'],['"selected_target_count": 2, "selected_endpoint_count": 6','"selected_target_count": 1, "selected_endpoint_count": 3'],['"target_count": 2, "printed_endpoints": 6, "required_project_dependencies": 101','"target_count": 1, "printed_endpoints": 3, "required_project_dependencies": 102']]),
 checked_staging:replace(funcs.checked_staging,[["e8-seam-heads-left624-source-staging-review-v1","e8-heads-source02-seam625-source-staging-review-v1"],["fixed Seam then Heads scope","fixed repaired Heads scope"],['record["selected_target_count"] == 2 and record["selected_endpoint_count"] == 6','record["selected_target_count"] == 1 and record["selected_endpoint_count"] == 3'],['record["accepted_dependency_count"] == 101','record["accepted_dependency_count"] == 102']]),
 freeze:replace(funcs.freeze,[["LEFT624","Seam625"],["SEAM_HEADS_Seam625","HEADS_SOURCE02_SEAM625"],["seam_heads_left624_source","heads_source02_seam625_source"],["e8-seam-heads-left624-source-freeze-receipt-v1","e8-heads-source02-seam625-source-freeze-receipt-v1"],["Freeze reviewed Seam and Heads over admitted Seam625","Freeze reviewed repaired Heads over admitted Seam625"],['"target_count": 2, "printed_endpoints": 6, "literal_modules": 0, "proof_modules": 2','"target_count": 1, "printed_endpoints": 3, "literal_modules": 0, "proof_modules": 1'],['"required_project_dependencies": 101','"required_project_dependencies": 102']])};
 for(const [name,body]of Object.entries(replacements))tr.all("complete changed function "+name,funcs[name],body,1);
 tr.all("opening source-only description",'"""Bound source-only preparation for Seam then Heads over admitted LEFT624.\nRestores the exact original623 plus accepted LEFT input without any proof replay.','"""Bound source-only preparation for repaired Heads over admitted Seam625.\nRestores the exact original624 plus accepted Seam input without any proof replay.',1);
 const driver=tr.text,driverPin=textPin(driver);
 outer.runner={path:C.controls+"/hosted_primitive_two_prepare.py",sha256:driverPin.sha256,bytes:driverPin.bytes};
 const outerText=JSON.stringify(outer,null,2)+"\n";
 return {assembler,assemblerPin,assembler_groups:ar.groups,driver,driverPin,driver_groups:tr.groups,outer,outerText,outerPin:textPin(outerText),globals,changed_functions:Object.keys(replacements)};
}
