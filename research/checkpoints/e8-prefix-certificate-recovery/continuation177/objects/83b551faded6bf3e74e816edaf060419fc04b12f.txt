function headsSource03Metadata(input,G) {
 const clone=x=>JSON.parse(JSON.stringify(x)), serialize=x=>JSON.stringify(x,null,2)+"\n";
 const c=input.config,old=JSON.parse(input.old_outer),oldPlan=JSON.parse(input.old_plan),oldStatic=JSON.parse(input.old_static);
 const desc=JSON.parse(input.old_descriptor),api=JSON.parse(input.current_api),oldStage=old.staging;
 desc.schema="p196.e8.heads-source03-seam625-runtime-source-descriptor.v1";
 for(const t of desc.targets){Object.assign(t,clone(c.source));t.source_API=clone(c.source_api);}
 Object.assign(desc,{source_packet:clone(c.source_peer_handoff),source_api:clone(c.source_api),
 source_inverse:clone(c.source_delta),current_source_review:clone(c.source_review),current_source_checks:clone(c.source_checks),source_root_adoption:clone(c.source_adoption),
 source_change_count:2,source_change_scope:"Exactly two reviewed elaboration repairs; all seven headers and three public types unchanged.",
 source_dependency_qualification:"The exact SOURCE02 dependency document is retained as historical input. Its target source is historical; all 102 current required records are bound separately to actual Seam625.",
 source_packet_qualification:"CURRENT_SOURCE_PACKET is the complete current genuine handoff; SOURCE_AUTHOR_MANIFEST and SOURCE_AUTHOR_CUSTODY are legacy role keys carrying the current genuine manifest and custody.",
 source_manifest:clone(c.source_manifest),source_custody:clone(c.source_custody)});
 if(JSON.stringify(desc.targets[0].intended_types.map(x=>x.source_header))!==JSON.stringify(api.public_types.map(x=>x.type)))throw Error("public statements differ");
 const descriptorText=serialize(desc),descriptorPin=G.textPin(descriptorText),stage=clone(oldStage);
 stage.input_checkpoint_prefix=c.checkpoint;stage.source_branch=c.local_branch;stage.source_plan_path=c.new_plan;
 stage.static_inputs.path=c.controls+"/STATIC_FILES.json";stage.proof_plan.path=c.checkpoint+"/bundle/proof_plan.json";
 stage.source_control_bindings=stage.source_control_bindings.map(r=>({...r,control_path:r.control_path.replace(input.old_controls,c.controls)}));
 const selected=[["heads_source",c.source,null],["source_packet",c.source_peer_handoff,null],["source_api",c.source_api,null],
 ["source_review",c.source_review,null],["source_review_checks",c.source_checks,null],
 ["source_author_manifest",c.source_manifest,"reviews/SOURCE_GENUINE_MANIFEST.json"],
 ["source_author_custody",c.source_custody,"reviews/SOURCE_GENUINE_CUSTODY.json"],["source_inverse",c.source_delta,null],["closed_source_descriptor",descriptorPin,null]];
 for(const[key,pin,newPath]of selected)stage[key]={...stage[key],...clone(pin),path:newPath||stage[key].path};
 stage.source_root_adoption={path:"reviews/CURRENT_SOURCE_ROOT_ADOPTION.json",...clone(c.source_adoption)};
 const evidencePins=new Map(selected.filter(([k])=>k!=="heads_source").map(([key])=>[oldStage[key].path,stage[key]]));
 stage.evidence_copies=oldStage.evidence_copies.map(item=>{const p=evidencePins.get(item.bundle_path),bundle_path=p?p.path:item.bundle_path;return {bundle_path,path:c.evidence+"/"+bundle_path.replaceAll("/","__"),sha256:p?.sha256||item.sha256,bytes:p?.bytes||item.bytes};});
 stage.evidence_copies.push({bundle_path:stage.source_root_adoption.path,path:c.evidence+"/"+stage.source_root_adoption.path.replaceAll("/","__"),sha256:c.source_adoption.sha256,bytes:c.source_adoption.bytes});
 stage.actual_metadata=stage.actual_metadata.map(row=>({...row,path:row.path.replace(input.old_evidence,c.evidence)}));
 stage.original_bundle_members=18;stage.fresh_data_write_count=21;stage.fresh_write_count=30;
 const plan=clone(oldPlan);plan.branch=c.local_branch;
 const target=plan.modules[plan.target_order[0]];target.sha256=c.source.sha256;target.bytes=c.source.bytes;
 plan.evidence=oldPlan.evidence.slice(0,465).concat(stage.evidence_copies,stage.actual_metadata).map((x,i)=>i<465?x:({path:x.path,sha256:x.sha256,bytes:x.bytes}));
 plan.support_files=oldPlan.support_files.slice(0,21).concat(stage.source_control_bindings.map(x=>({path:x.path,sha256:x.sha256,bytes:x.bytes})));
 const ps=clone(oldPlan.heads_source02_seam625_staging);delete plan.heads_source02_seam625_staging;
 ps.current_source_review=clone(stage.source_review);ps.current_source_API=clone(stage.source_api);ps.actual_metadata=clone(stage.actual_metadata);ps.source_control_installations=clone(stage.source_control_bindings);
 plan.heads_source03_seam625_staging=ps;
 const planText=serialize(plan),planPin=G.textPin(planText);stage.proof_plan={path:stage.proof_plan.path,sha256:planPin.sha256,bytes:planPin.bytes};
 const stat=clone(oldStatic);stat.schema="e8-heads-source03-seam625-hosted-static-input-files-v1";stat.input_checkpoint_prefix=c.checkpoint;
 const byOldPath=new Map(selected.map(([key])=>["bundle/"+oldStage[key].path,stage[key]]));
 stat.bundle_files=oldStatic.bundle_files.map(row=>{if(row.path==="bundle/proof_plan.json")return{path:row.path,sha256:planPin.sha256,bytes:planPin.bytes};const p=byOldPath.get(row.path);return p?{path:"bundle/"+p.path,sha256:p.sha256,bytes:p.bytes}:row;});
 stat.bundle_files.push({path:"bundle/"+stage.source_root_adoption.path,sha256:c.source_adoption.sha256,bytes:c.source_adoption.bytes});
 stat.bundle_files.sort((x,y)=>x.path<y.path?-1:x.path>y.path?1:0);
 stat.bundle_file_count=stat.bundle_files.length;stat.bundle_bytes=stat.bundle_files.reduce((n,x)=>n+x.bytes,0);
 const staticText=serialize(stat),staticPin=G.textPin(staticText);stage.static_inputs={path:c.controls+"/STATIC_FILES.json",sha256:staticPin.sha256,bytes:staticPin.bytes};
 if(plan.evidence.length!==484||plan.support_files.length!==30||stage.evidence_copies.length!==16)throw Error("scope differs");
 if(JSON.stringify(plan.evidence.slice(0,465))!==JSON.stringify(oldPlan.evidence.slice(0,465))||JSON.stringify(plan.support_files.slice(0,21))!==JSON.stringify(oldPlan.support_files.slice(0,21)))throw Error("historical prefixes changed");
 return {descriptor:{text:descriptorText,pin:descriptorPin,value:desc},proof_plan:{text:planText,pin:planPin,value:plan},static:{text:staticText,pin:staticPin,value:stat},staging:stage};
}
