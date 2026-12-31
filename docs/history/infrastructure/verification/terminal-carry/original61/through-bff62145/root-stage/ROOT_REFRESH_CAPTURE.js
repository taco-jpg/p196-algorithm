
async function refreshNative61Capture(){
 const pub=new Function("tools","store","load",load("publish_text_helper")+";return publish;")(tools,store,load);
 const diff=new Function(load("native61_diff_helper")+";return diff;")();
 const priorCapture=load("native61_final_capture_pin"),base=load("native61_bound_ancestry");
 const old=load("native61_live_metadata"),more=load("native61_stage_new_metadata"),seen=new Set(old.map(x=>x.record.commit));
 if(more.some(x=>seen.has(x.record.commit)))throw Error("Duplicate append");
 for(const x of more)await pub("native61_gitmeta_"+x.record.commit,x.raw);
 await pub("native61_stage_ref",load("native61_stage_ref_raw"));await pub("native61_stage_compare",load("native61_stage_compare_raw"));
 const metadata=[...old,...more],head=load("native61_stage_ref").object.sha;let prev=base.checkpoint_parent;
 for(const x of metadata){if(x.record.parents.length!==1||x.record.parents[0]!==prev)throw Error("Metadata link mismatch "+x.record.commit);prev=x.record.commit;}
 if(prev!==head)throw Error("Head mismatch");
 const chain=JSON.parse(JSON.stringify(base));chain.checkpoint_parent=head;chain.records=[...metadata.map(x=>x.record).reverse(),...base.records];chain.prefix_record_count=chain.records.length;chain.full_record_count=chain.prefix_record_count+chain.suffix_record_count;
 if(chain.prefix_record_count>640||chain.suffix_record_count>128||chain.full_record_count>768)throw Error("Bounds");
 store("native61_live_metadata",metadata);store("native61_final_ancestry",chain);const ap=await pub("native61_final_ancestry",JSON.stringify(chain,null,2)+"\n");
 const manifest=JSON.parse(JSON.stringify(load("native61_bound_manifest")));manifest.inspected_head=head;store("native61_final_manifest",manifest);const mp=await pub("native61_final_manifest",JSON.stringify(manifest,null,2)+"\n");
 const obs=JSON.parse(JSON.stringify(load("native61_bound_observation")));obs.controller=load("native61_frozen_controller_pin");obs.preparation.controller=obs.controller;obs.evidence_ancestry_pin=ap;obs.manifest_sha256=mp.sha256;obs.preparation.manifest=mp;obs.root_freeze_required=false;obs.preparation_status="ROOT_FROZEN_NATIVE61_TERMINAL_CONTINUATION";obs.preparation.status=obs.preparation_status;
 obs.capture_retrieval_qualification += " Root final stage-parent extension:"+metadata.length+" more full authenticated single-parent metadata records through "+head+"; unchanged"+base.prefix_record_count+" prior prefix plus"+base.suffix_record_count+" immutable suffix,"+chain.prefix_record_count+" prefix/"+chain.full_record_count+" total. This is an exact prepared-parent observation, not a live workflow-history completeness claim. No workflow-history collection or failed metadata retry was performed.";
 store("native61_final_observation",obs);await pub("native61_final_observation",JSON.stringify(obs,null,2)+"\n");
 const capture={schema:"P196_NATIVE61_ROOT_STAGE_CAPTURE_V2",prior_ancestry:load("native61_bound_ancestry_pin"),final_ancestry:ap,captured_head:head,captured_ref:load("native61_stage_ref_pin"),preserved_reviewed_capture:load("native61_reviewed_final_capture_pin"),previous_prepared_capture:priorCapture,additional_compare:load("native61_stage_compare_pin"),metadata:metadata.map(x=>x.record),preserved_prefix:base.prefix_record_count,new_prefix_records:metadata.length,total_prefix:chain.prefix_record_count,suffix:chain.suffix_record_count,total:chain.full_record_count,source_checkpoint:load("cp503_commit"),independent_control_peer:load("native61_final_peer_index_pin"),history_collection_requests:0,workflow_history_retry:false,ancestry_metadata_retry:false,source_or_controller_invocations:0};
 store("native61_final_capture",capture);const cp=await pub("native61_final_capture",JSON.stringify(capture,null,2)+"\n");
 const ba={...base},ch={...chain};delete ba.records;delete ch.records;
 const d={schema:"P196_NATIVE61_ROOT_FINAL_CAPTURE_DELTA_V2",status:"STATIC_VERIFIED_PREPARED_PARENT_CAPTURE",source_approval:load("native61_root_approval_pin"),interface:load("native61_interface_pin"),controller:load("native61_frozen_controller_pin"),controller_inverse:load("native61_root_freeze_inverse_pin"),independent_control_peer:load("native61_final_peer_index_pin"),ancestry:{before:load("native61_bound_ancestry_pin"),after:ap,field_changes:diff(ba,ch),prepended:metadata.map(x=>x.record).reverse(),preserved_prefix_exact:JSON.stringify(chain.records.slice(metadata.length))===JSON.stringify(base.records),preserved_count:base.records.length},manifest:{before:load("native61_bound_manifest_pin"),after:mp,changes:diff(load("native61_bound_manifest"),manifest)},observation:{before:load("native61_bound_observation_pin"),after:load("native61_final_observation_pin"),changes:diff(load("native61_bound_observation"),obs)},capture:cp,root_ref_mutations:0,compiler_invocations:0};
 if(!d.ancestry.preserved_prefix_exact||d.manifest.changes.length!==1)throw Error("Capture scope mismatch");
 store("native61_final_capture_delta",d);await pub("native61_final_capture_delta",JSON.stringify(d,null,2)+"\n");
 store("native61_stage_parent",head);store("native61_stage_parent_tree",metadata.at(-1).record.tree);
 return{head,prefix:chain.prefix_record_count,suffix:chain.suffix_record_count,total:chain.full_record_count,ancestry:ap,manifest:mp,observation:load("native61_final_observation_pin"),capture:cp};
}