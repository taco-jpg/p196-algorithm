function reviewDerivatives(n,H,K){
 const {get,raw,norm,eq,transform}=K,d=get("exact_source_derivation.json");
 const a=raw("source/current_base_recurrent_permutation_trial.js"),ip=raw("source/admit_current_product_inputs.js"),ic=raw("launch/run_input_admission.js");
 const donor=raw("reference/saturation_donor_sparse_trial0003.js"),callerDonor=raw("reference/input_admission_caller_donor.js");
 for(const z of [...d.retained_blocks,{name:"fresh_queue_core",...d.fresh_queue_core}]){
   const x=donor.slice(z.donor_offset_utf16,z.donor_offset_utf16+z.bytes),y=a.slice(z.current_offset_utf16,z.current_offset_utf16+z.bytes);
   eq("retained/"+z.name+"/donor_pin",H.describe(x),norm(z));eq("retained/"+z.name+"/current_pin",H.describe(y),norm(z));eq("retained/"+z.name+"/whole_bytes",x,y);
 }
 for(const r of d.derivative_rows){
   const marker=r.name==="fresh_saturation"?"function saturateFiniteCompletion(":"function collectConflictSupport(";
   eq("delta/"+r.name+"/unique_donor_entry",donor.split(marker).length-1,1);
   const before=donor.slice(donor.indexOf(marker),donor.indexOf(marker)+r.donor.bytes),after=a.slice(r.current_adapter_offset_utf16,r.current_adapter_offset_utf16+r.current.bytes);
   transform("delta/"+r.name,before,after,r.operations,r.donor,r.current);
 }
 eq("saturation_metadata_edit_count",d.derivative_rows[0].operations.length,3);eq("conflict_projection_metadata_edit_count",d.derivative_rows[1].operations.length,2);eq("total_metadata_edit_count",d.total_metadata_edits,5);eq("caller_edit_count",d.admission_caller.operations.length,20);
 transform("admission_caller_delta",callerDonor,ic,d.admission_caller.operations,d.admission_caller.donor,d.admission_caller.current);
 const correction=get("history/prefreeze_parse_count_correction.json");
 let old=raw("history/prefreeze_parse_count_program.js"),cur=old,ops=[];
 for(const o of correction.operations){eq("prefreeze_unique_before/"+ops.length,cur.split(o.before).length-1,1);ops.push({...o,offset_utf16:cur.indexOf(o.before)});cur=cur.replace(o.before,o.after);}
 transform("prefreeze_completed_parse_count",old,ip,ops,correction.original,correction.current);
 eq("prefreeze_caller_before_pin",H.describe(raw("history/prefreeze_parse_count_caller.js")),correction.caller_before);eq("prefreeze_caller_after_pin",H.describe(ic),correction.caller_after);
 const cop=d.admission_caller.operations.at(-1);
 eq("prefreeze_caller_pin_propagation",raw("history/prefreeze_parse_count_caller.js").slice(0,cop.offset_utf16)+cop.after+raw("history/prefreeze_parse_count_caller.js").slice(cop.offset_utf16+cop.before.length),ic);
 eq("prefreeze_source_not_invoked",[correction.program_invocations,correction.input_reads,correction.payload_parses],[0,0,0]);
}
