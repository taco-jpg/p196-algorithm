(function(F,C,N,constants,functions,validator,G) {
const clone=x=>JSON.parse(JSON.stringify(x)), j=v=>JSON.stringify(v,null,2)+"\n";
const mk=t=>({text:t,pin:G.textPin(t)});const py=v=>{
 if(v===null)return "None"; if(v===true)return "True";if(v===false)return "False";
 if(Array.isArray(v))return "["+v.map(py).join(", ")+"]";
 if(typeof v==="object")return "{"+Object.entries(v).map(([k,x])=>JSON.stringify(k)+": "+py(x)).join(", ")+"}";
 return JSON.stringify(v);
};
const parts=F.actualparts.value;let assembler=F.partshelper.text;
const subs=[
 ["49cc6259d8474d5e6561d6e32c1e34a184763291f265bb971d7658f395344b3b",parts.original_member_sha256],
 ["236498828",String(parts.original_member_bytes)],["cff2939dbd60082dbf35c2b3a60beb1afc5e41dd",parts.original_member_git_blob_sha],
 ["c48676cf4e4abf344ae3938a8b61dbf57298a815e537043627925f087899a954",F.actualparts.pin.sha256],
 ["25495",String(F.actualparts.pin.bytes)],
 ["reports/research/EightCropClockAfter622Intake01/52045473043/original_member_parts/17950832600/packed/intake_delta_content.zip",
 C.original_prefix+"/original_member_parts/18011861910/packed/intake_delta_content.zip"],
 ["reports/research/EightCropClockAfter622Intake01/52045473043/original_output/packed/intake_delta_content.zip",parts.original_member_path],
 ["17950832600","18011861910"],["829842752",String(parts.original_crc32)],["==57","==67"],["original_parts=57","original_parts=67"]
];
const assemblerDelta=[];for(const [a,b]of subs){const count=assembler.split(a).length-1;if(!count)throw Error("assembler literal absent:"+a);assemblerDelta.push({before:a,after:b,count});assembler=assembler.split(a).join(b);}
const assemblerFile=mk(assembler);
const helpers=clone(F.oldouter.value.helpers);
helpers.delta_parts={path:C.controls+"/reassemble_foundation624.py",sha256:assemblerFile.pin.sha256,bytes:assemblerFile.pin.bytes};
helpers.delta_content={path:C.controls+"/restore_foundation624.py",sha256:F.foundationrestore.pin.sha256,bytes:F.foundationrestore.pin.bytes};
const artifacts=clone(F.oldouter.value.artifacts);
artifacts.delta={archive:{bytes:parts.original_member_bytes,sha256:parts.original_member_sha256},
 manifest_sha256:"e5381b2914d5fcb31ea8a5d1d958cae6023109d91c1e9869f84b693d9f4cafab",
 parts_manifest:{path:C.original_prefix+"/original_member_parts/18011861910/packed/intake_delta_content.zip/PARTS.json",sha256:F.actualparts.pin.sha256,bytes:F.actualparts.pin.bytes},
 logical_archive_path:parts.original_member_path};
const originalIntake={...clone(F.oldouter.value.original_intake),controller_sha256:F.df79.pin.sha256,
 plan:{path:C.controls+"/fixed_input/FOUNDATION624_SOURCE_PINS.json",sha256:F.actualplan.pin.sha256,bytes:F.actualplan.pin.bytes}};
const values={
 BRANCH:C.branch,WORKFLOW:C.workflow,SCHEMA:"e8-postseven-late-foundation624-source-prepare-plan-v1",
 PARTITION_TRANSPORT:F.foundationrestore.pin.sha256,INTAKE_PLAN_SHA:F.actualplan.pin.sha256,
 DELTA_ZIP:artifacts.delta.archive,RESULT_ZIP:{bytes:F.actualplan.value.transport_artifact.bytes,sha256:F.actualplan.value.transport_artifact.sha256},
 DELTA_MANIFEST:artifacts.delta.manifest_sha256,MASTER:F.actualplan.value.transport_artifact.execution_sha256,
 GATE_MANIFEST:F.actualplan.value.transport_artifact.gate_manifest_sha256,NATIVE_CONTEXT:F.actualplan.value.transport_artifact.native_context_sha256,
 HELPERS:helpers,ARTIFACTS:artifacts,ORIGINAL_INTAKE:originalIntake,C11:C.controls,ACCEPTED:N.accepted,
 STATIC_INPUTS:N.stage.static_inputs,INPUT_CHECKPOINT:C.cp,STAGING:N.stage,
 BUNDLE_BINDINGS:N.staticfile.value.bundle_files,NEW_PLAN:C.source_plan,EVIDENCE_PREFIX:C.evidence_prefix,
 LOCAL_BRANCH:C.local_branch,COHORT_ID:C.cohort,TARGET_ORDER:N.descriptor.value.target_order,TARGET_BINDINGS:N.targets,
 EXPECTED_COUNTS:N.counts,EXPECTED_SCOPE:N.scope,INPUT_VALIDATOR_SHA:F.df79.pin.sha256,
 INPUT_PLAN_VALUE:F.actualplan.value,NATIVE_RESULT_INTAKE:N.resultIntake,SOURCE_CONTROL_BINDINGS:N.sourceControls
};
let driver=F.olddriver.text;
const edits=[];
for(const c of constants){if(Object.hasOwn(values,c.name))edits.push({role:"constant:"+c.name,start:c.start,end:c.end,before:c.text,after:c.name+" = "+py(values[c.name])+"\n"});}
const replacements=[
 ["e8-prefix-clock-crop623","e8-postseven-late-foundation624"],
 ["prefix_clock_crop623","postseven_late_foundation624"],
 ["PREFIX_CLOCK_CROP623","POSTSEVEN_LATE_FOUNDATION624"],
 ["accepted_crop623","accepted_foundation624"],["ADMITTED_CROP623","ADMITTED_FOUNDATION624"],
 ["Crop623","Foundation624"],["CROP623","FOUNDATION624"],
 ["unchanged_c458_crop623_original_contexts","unchanged_df79_foundation624_original_contexts"],
 ["unchanged_c458_recovered_invoked","unchanged_df79_recovered_invoked"],
 ["original622_and_accepted_Crop_contexts_preserved","original623_and_accepted_Foundation_contexts_preserved"],
 ["ORIGINAL_CROPCLOCK_ACTUAL_NATIVE_RESULT_INPUT_PLAN","ORIGINAL_FOUNDATION_PASSED_PREFIX_FROM_FAILED_NATIVE_BATCH_INPUT_PLAN"],
 ["fixed standalone PrefixClock","fixed PostSeven then Late"],
 ["reviewed normalized PrefixClock","reviewed PostSeven and Late"],
 ["Exact 24-input","Exact 21-input"]
];
const targeted={
 original_recovered:[['len(recovered["modules"]) == 623','len(recovered["modules"]) == 624']],
 restore:[['"--accepted-pairs", "623"','"--accepted-pairs", "624"']],
 accepted_metadata:[
 ['receipt["pairs"] == len(modules) == 623','receipt["pairs"] == len(modules) == 624'],
 ['receipt["reused_existing_pair_count"] == 622','receipt["reused_existing_pair_count"] == 623'],
 ['receipt["parent_master_status"] == "passed"','receipt["parent_master_status"] == "failed"'],
 ["ab3298da8211f9d563bfd006e77a0a1861a2bb323e437c41bac04eda1cfd79a3",F.oldouter.value.accepted_input.intake_receipt_sha256],
 ["original622 plus accepted Crop-only","original623 plus accepted Foundation-only"]
 ],
 validate_static:[['== 24 and','== 21 and']],
 prepare:[
 ['== 27,','== 24,'],['== 34,','== 31,'],
 ['"selected_target_count": 1, "selected_endpoint_count": 1','"selected_target_count": 2, "selected_endpoint_count": 4'],
 ['"target_count": 1, "printed_endpoints": 1, "required_project_dependencies": 101','"target_count": 2, "printed_endpoints": 4, "required_project_dependencies": 102']
 ],
 checked_staging:[
 ['record["selected_target_count"] == 1 and record["selected_endpoint_count"] == 1','record["selected_target_count"] == 2 and record["selected_endpoint_count"] == 4'],
 ['record["accepted_dependency_count"] == 101','record["accepted_dependency_count"] == 102']
 ],
 freeze:[
 ['"target_count": 1, "printed_endpoints": 1, "literal_modules": 0, "proof_modules": 1','"target_count": 2, "printed_endpoints": 4, "literal_modules": 0, "proof_modules": 2'],
 ['"required_project_dependencies": 101','"required_project_dependencies": 102']
 ]
};
for(const fn of functions){
 const before=driver.slice(fn.start,fn.end);let after=before;
 if(fn.name==="validate_primitive_plan")after=validator;
 else {
  for(const [a,b]of replacements)after=after.split(a).join(b);
  for(const [a,b]of targeted[fn.name]||[]){if(!after.includes(a))throw Error(fn.name+" missing "+a);after=after.split(a).join(b);}
 }
 if(before!==after)edits.push({role:"function:"+fn.name,start:fn.start,end:fn.end,before,after});
}
const oldDoc='"""Bound source-only preparation for normalized standalone PrefixClock over admitted Crop623.\nRestores the exact original622 plus accepted Crop input without any proof replay.\nNo intake main, compiler/checker, predicate, query, data generation or accepted-source replay.\n"""';
const newDoc='"""Bound source-only preparation for PostSeven then Late over admitted Foundation624.\nRestores the exact original623 plus accepted Foundation input without any proof replay.\nNo intake main, compiler/checker, predicate, query, data generation or accepted-source replay.\n"""';
if(!driver.includes(oldDoc))throw Error("doc");
edits.push({role:"source-specific docstring",start:driver.indexOf(oldDoc),end:driver.indexOf(oldDoc)+oldDoc.length,before:oldDoc,after:newDoc});
edits.sort((a,b)=>a.start-b.start);let shift=0,last=0;for(const e of edits){if(e.start<last)throw Error("overlap");e.new_start=e.start+shift;e.new_end=e.new_start+e.after.length;shift+=e.after.length-e.before.length;last=e.end;}
for(const e of [...edits].reverse())driver=driver.slice(0,e.start)+e.after+driver.slice(e.end);
let reverse=driver;for(const e of [...edits].reverse())reverse=reverse.slice(0,e.new_start)+e.before+reverse.slice(e.new_end);
if(reverse!==F.olddriver.text)throw Error("driver reverse");
return {assembler:assemblerFile,assemblerDelta,helpers,artifacts,originalIntake,driver:mk(driver),driverEdits:edits,constants:values};
})