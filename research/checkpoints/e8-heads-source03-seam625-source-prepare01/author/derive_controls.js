function headsSource03Controls(input,G) {
 const c=input.config,m=input.metadata,changes=[],clone=x=>JSON.parse(JSON.stringify(x));
 function replace(text,before,after,name,all=false){if(before===after)return text;const offsets=[];let p=0;while((p=text.indexOf(before,p))>=0){offsets.push(p);p+=before.length;}if(!offsets.length||(!all&&offsets.length!==1))throw Error("replacement count: "+name);changes.push({name,old:before,new:after,old_offsets_utf16:offsets,new_offsets_utf16:offsets.map((x,i)=>x+i*(after.length-before.length))});return text.split(before).join(after);}
 function py(x){if(x===null)return"None";if(x===true)return"True";if(x===false)return"False";if(typeof x==="string"||typeof x==="number")return JSON.stringify(x);if(Array.isArray(x))return"["+x.map(py).join(", ")+"]";return"{"+Object.keys(x).map(k=>JSON.stringify(k)+": "+py(x[k])).join(", ")+"}";}
 function rename(value){return JSON.parse(JSON.stringify(value).split(input.old_controls).join(c.controls).split(input.old_checkpoint).join(c.checkpoint));}
 let driver=input.old_driver;const globals=clone(input.old_globals),targets=clone(globals.TARGET_BINDINGS);
 for(const t of Object.values(targets)){t.sha256=c.source.sha256;t.bytes=c.source.bytes;}
 const updates={BRANCH:c.branch,WORKFLOW:c.workflow,SCHEMA:"e8-heads-source03-seam625-source-prepare-plan-v1",C11:c.controls,
 HELPERS:rename(globals.HELPERS),ORIGINAL_INTAKE:rename(globals.ORIGINAL_INTAKE),STATIC_INPUTS:m.staging.static_inputs,INPUT_CHECKPOINT:c.checkpoint,STAGING:m.staging,
 BUNDLE_BINDINGS:m.static.value.bundle_files,NEW_PLAN:c.new_plan,EVIDENCE_PREFIX:c.evidence,LOCAL_BRANCH:c.local_branch,COHORT_ID:c.cohort,TARGET_BINDINGS:targets,SOURCE_CONTROL_BINDINGS:m.staging.source_control_bindings};
 for(const[name,value]of Object.entries(updates)){const match=driver.match(new RegExp("^"+name+" = [^\\n]*$","m"));if(!match)throw Error("missing global "+name);driver=replace(driver,match[0],name+" = "+py(value),"global_"+name);}
 driver=replace(driver,input.old_validator,input.current_validator,"validate_primitive_plan_current_metadata_guard");
 const literals=[
 ["e8-heads-source02-seam625-checkout","e8-heads-source03-seam625-checkout","nested_source_checkout"],
 ["e8-heads-source02-seam625-hosted-static-input-files-v1","e8-heads-source03-seam625-hosted-static-input-files-v1","static_schema"],
 ['len(manifest["bundle_files"]) == 17','len(manifest["bundle_files"]) == 18',"bundle_count"],
 ["Exact 17-input copy readback differs","Exact 18-input copy readback differs","bundle_count_diagnostic"],
 ['len({name for name, _ in prepared}) == 20','len({name for name, _ in prepared}) == 21',"data_write_count"],
 ['STAGING["fresh_write_count"] == 29','STAGING["fresh_write_count"] == 30',"all_write_count"],
 ["e8-heads-source02-seam625-source-staging-review-v1","e8-heads-source03-seam625-source-staging-review-v1","staging_schema"],
 ["HEADS_SOURCE02_SEAM625_STAGED_SOURCE_ONLY_NOT_COMPILED","HEADS_SOURCE03_SEAM625_STAGED_SOURCE_ONLY_NOT_COMPILED","prepare_status"],
 ["heads_source02_seam625_source_pins.json","heads_source03_seam625_source_pins.json","freeze_plan_filename"],
 ["heads_source02_seam625_source.bundle","heads_source03_seam625_source.bundle","freeze_bundle_filename"],
 ["e8-heads-source02-seam625-source-freeze-receipt-v1","e8-heads-source03-seam625-source-freeze-receipt-v1","freeze_schema"],
 ["HEADS_SOURCE02_SEAM625_FROZEN_NOT_COMPILED","HEADS_SOURCE03_SEAM625_FROZEN_NOT_COMPILED","freeze_status"]];
 for(const[b,n,name]of literals)driver=replace(driver,b,n,name,true);
 const driverChanges=changes.splice(0),driverPin=G.textPin(driver),outer=rename(JSON.parse(input.old_outer));
 Object.assign(outer,{schema:updates.SCHEMA,branch:c.branch,workflow_path:c.workflow,runner:{path:c.controls+"/hosted_primitive_two_prepare.py",sha256:driverPin.sha256,bytes:driverPin.bytes},helpers:updates.HELPERS,staging:m.staging});
 const outerText=JSON.stringify(outer,null,2)+"\n",outerPin=G.textPin(outerText);let workflow=input.old_workflow;
 const groups=[
 ["e8-heads-source02-seam625","e8-heads-source03-seam625","branch_checkpoint_and_artifact_namespace"],
 ["e8_heads_source02_seam625","e8_heads_source03_seam625","control_namespace"],
 ["heads_source02_seam62501","heads_source03_seam62501","staged_plan_and_evidence_namespace"],
 ["HEADS_SOURCE02_SOURCE_PREPARATION_AND_PRESERVATION_PASS","HEADS_SOURCE03_SOURCE_PREPARATION_AND_PRESERVATION_PASS","source_receipt_status"],
 ["Heads SOURCE02","Heads SOURCE03","display_identity"],
 ["SOURCE_AUTHOR_CUSTODY.json","SOURCE_GENUINE_CUSTODY.json","current_genuine_custody_alias"],
 ["SOURCE_AUTHOR_MANIFEST.json","SOURCE_GENUINE_MANIFEST.json","current_genuine_manifest_alias"],
 [G.textPin(input.old_outer).sha256,outerPin.sha256,"outer_exact_digest"]];
 for(const[b,n,name]of groups)workflow=replace(workflow,b,n,name,true);
 const anchor="            /"+c.checkpoint+"/bundle/reviews/CURRENT_SOURCE_GENUINE.json\n";
 workflow=replace(workflow,anchor,anchor+"            /"+c.checkpoint+"/bundle/reviews/CURRENT_SOURCE_ROOT_ADOPTION.json\n","source_root_adoption_checkout_selector");
 const workflowChanges=changes.splice(0),workflowPin=G.textPin(workflow);
 function undo(text,groups){for(const g of [...groups].reverse())for(const p of [...g.new_offsets_utf16].reverse()){if(text.slice(p,p+g.new.length)!==g.new)throw Error("inverse "+g.name);text=text.slice(0,p)+g.old+text.slice(p+g.new.length);}return text;}
 if(undo(driver,driverChanges)!==input.old_driver||undo(workflow,workflowChanges)!==input.old_workflow)throw Error("inverse differs");
 return{driver:{text:driver,pin:driverPin,groups:driverChanges},outer:{text:outerText,pin:outerPin,value:outer},workflow:{text:workflow,pin:workflowPin,groups:workflowChanges},updated_globals:updates};
}
