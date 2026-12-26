(function(oldText,midText,currentText,baseDelta,bindingDelta,sourceInputs,H,workflow){
const old=JSON.parse(oldText),mid=JSON.parse(midText),cur=JSON.parse(currentText),checks=[],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),clone=x=>JSON.parse(JSON.stringify(x)),ck=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);};
const apply=(value,ops,inverse)=>{const x=clone(value);for(const o of inverse?ops.slice().reverse():ops){const operation=o.operation||"replace";if(operation==="add"){if(inverse){ck("inverse added "+o.field,same(x[o.field],o.after));delete x[o.field];}else{ck("forward added "+o.field,!Object.hasOwn(x,o.field));x[o.field]=clone(o.after);}}else{ck((inverse?"inverse ":"forward ")+o.field,same(x[o.field],inverse?o.after:o.before));x[o.field]=clone(inverse?o.before:o.after);}}return x;};
ck("base28 edits",baseDelta.edits.length===28);
ck("config baseline28 forward",JSON.stringify(apply(old,baseDelta.edits,false),null,2)+"\n"===midText);
ck("config baseline28 inverse",JSON.stringify(apply(mid,baseDelta.edits,true),null,2)+"\n"===oldText);
ck("binding5 edits",bindingDelta.operations.length===5);
ck("config binding5 forward",JSON.stringify(apply(mid,bindingDelta.operations,false),null,2)+"\n"===currentText);
ck("config binding5 inverse",JSON.stringify(apply(cur,bindingDelta.operations,true),null,2)+"\n"===midText);
const changed=new Set([...baseDelta.edits,...bindingDelta.operations].map(o=>o.field));for(const k of Object.keys(old))if(!changed.has(k))ck("complete old config section "+k,same(old[k],cur[k]));
for(const[k,v]of Object.entries(sourceInputs.pins))ck("complete config pin "+k,same(cur[k],{git_blob:v.git_blob,bytes:v.bytes,sha256:v.sha256}));
ck("config inert schema/scope",cur.schema==="p196-z8-remaining-one-source-verification-inputs-v1"&&cur.ready===false&&same(cur.scope,sourceInputs.restoration.scope));
ck("full limits and official toolchain exact",same(cur.limits,old.limits)&&same(cur.toolchain,old.toolchain)&&same(cur.actions,old.actions));
ck("fixed36 required",cur.required_synthetic_tests===36&&workflow.includes('cfg["required_synthetic_tests"] != 36'));
ck("historical checkpoint explicit",cur.source_checkpoint==="1186985b708fc76b685347cf07a4a068cb8b7e9e"&&cur.source_packet.original_source_checkpoint===cur.source_checkpoint);
ck("correct current source overlay",cur.source_packet.current_actual_correction.current.git_blob==="e821c20da6c394f4289320fbd4f18f055dbcc7be"&&cur.source_packet.current_actual_correction.status==="NOT_INVOKED");
ck("old two official selections preserved",same(cur.selected_official_modules,old.selected_official_modules)&&cur.selected_official_modules.length===2);
ck("exact shared-root scope",cur.import_layout_verification.retained_read_only_original_links===172&&cur.import_layout_verification.new_output_links===1&&cur.import_layout_verification.old_objects_in_new_output_library===0&&cur.import_layout_verification.synthetic_fixture_requirement===36);
ck("matching branch/path namespace",cur.branch==="ci/494839-z8-remaining-one-source-verification"&&cur.workflow===".github/workflows/p196_z8_remaining_one_source_verification.yml");
ck("all four remaining invalid slots declared",cur.source_stage_commit==="PENDING_Z8_REMAINING_ONE_SOURCE_STAGE_COMMIT"&&cur.source_stage_tree==="PENDING_Z8_REMAINING_ONE_SOURCE_STAGE_TREE"&&cur.controller_review.git_blob==="PENDING_CONTROLLER_REVIEW"&&cur.controller_comparison.git_blob==="PENDING_CONTROLLER_COMPARISON");
ck("original artifact retention truthful",cur.evidence.old_original_actions_artifact_downloads===0&&cur.evidence.successful_objects_retained_immediately===true&&cur.evidence.upload_new_library_on_any_exit===true&&cur.evidence.no_automatic_ref_or_ledger_publication===true);
for(const key of [...sourceInputs.controller.matchAll(/\bcfg\["([A-Za-z0-9_]+)"\]/g)].map(m=>m[1]))ck("controller config field exists "+key,Object.hasOwn(cur,key));
for(const key of [...workflow.matchAll(/\bcfg\["([A-Za-z0-9_]+)"\]/g)].map(m=>m[1]))ck("workflow config field exists "+key,Object.hasOwn(cur,key));
return {check_count:checks.length,checks,whole_inverse_regions:[28,5],config_pin:H.pin(currentText),preserved_sections:Object.keys(old).filter(k=>!changed.has(k)),pending_slots:["source_stage_commit","source_stage_tree","controller_review","controller_comparison"],current_config:cur};
})
