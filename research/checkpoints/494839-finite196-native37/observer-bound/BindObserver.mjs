function bindNative37Observer(d,H){
 const eq=(a,b)=>H.equal(a,b),need=(v,m)=>{if(!v)throw Error(m);};
 for(const[k,w]of Object.entries(d))if(w&&w.pin&&typeof w.raw==="string")need(eq(H.textPin(w.raw),w.pin),"Whole input "+k);
 const old=d.unbound_plan.data,a=d.activation.data,e=d.publisher_entry.data,r=d.publisher_result.data,q=d.publisher_receipt.data,o=d.log_receipt.data.origin;
 need(old.status==="UNBOUND_PREPARATION_ONLY_ACTUAL_NATIVE37_ORIGIN_UNASSIGNED","Exact unentered preparation");
 need(o.run_id===53257872869&&o.job_id===164929822729&&o.attempt===1&&o.run_number===1,"Exact Root original identifiers");
 need(o.head===r.commit&&o.stage===r.parent&&a.stage_commit===o.stage&&q.head===o.head&&q.actual_parent===o.stage,"Exact actual publication origin");
 need(q.publication_successful===true&&q.publisher_invocations===1&&r.ref.success===true,"One successful actual publisher");
 need(eq(q.entry,d.publisher_entry.pin)&&eq(q.result,d.publisher_result.pin)&&eq(q.activation,d.activation.pin)&&eq(r.activation,d.activation.pin),"Separate exact publication entry/result/receipt");
 for(const k of ["controller","manifest","workflow"])need(eq(a[k],old.frozen[k])&&eq(e[k],old.frozen[k])&&eq(d.release.data[k],old.frozen[k])&&eq(d.control_peer.data.subject[k],old.frozen[k]),"Frozen control "+k);
 need(eq(a.peer,d.control_peer.pin)&&eq(a.release,d.release.pin)&&eq(e.peer,d.control_peer.pin)&&eq(e.release,d.release.pin)&&eq(d.release.data.peer,d.control_peer.pin),"Actual Root peer and release");
 need(e.stage.commit===o.stage&&eq(e.stage_readback,d.stage_readback.pin)&&d.stage_readback.data.commit===o.stage&&d.stage_readback.data.mismatches===0&&d.stage_readback.data.checks.every(x=>x.matched===true),"Exact publication-stage readback");
 need(d.log_receipt.data.complete_original_job_log_requests===1,"One original native job log");
 need(d.run.data.id===o.run_id&&d.run.data.head_sha===o.head&&d.run.data.status==="completed"&&d.run.data.run_number===1&&d.run.data.run_attempt===1,"Whole actual terminal run");
 need(d.jobs.data.jobs.length===1&&d.jobs.data.jobs[0].id===o.job_id&&d.jobs.data.jobs[0].run_id===o.run_id,"Whole actual sole original job");
 need(d.original_result.data.run_id===o.run_id&&d.original_result.data.head===o.head&&eq(d.original_result.data.inventory,d.original_inventory.pin),"Exact original result and inventory");
 need(d.original_inventory.data.run_id===o.run_id&&d.original_inventory.data.head===o.head&&d.original_inventory.data.file_count===80&&d.original_inventory.data.total_bytes===4643036,"Exact complete actual inventory");
 for(const k of ["run","jobs","activation"])need(eq(d.custody.data.documents[k],d[k].pin),"Custody document "+k);
 for(const k of ["result","inventory"])need(eq(d.custody.data.documents[k],d["original_"+k].pin),"Custody document "+k);
 need(eq(d.member_readback.data.origin,o)&&eq(d.member_readback.data.result,d.original_result.pin)&&eq(d.member_readback.data.inventory,d.original_inventory.pin),"Exact current whole-byte readback");
 need(d.member_readback.data.commit===d.physical_readback.data.commit&&eq(d.member_readback.data.checkpoint_readback,d.physical_readback.pin)&&d.physical_readback.data.mismatches===0,"Exact physical current evidence");
 const p=JSON.parse(d.unbound_plan.raw);
 p.status="BOUND_TO_EXACT_ORIGINAL_NATIVE37_PENDING_ROOT_REVIEW";
 p.frozen.control_peer=d.control_peer.pin;p.frozen.release=d.release.pin;p.frozen.activation=d.activation.pin;
 p.original_activation=JSON.parse(d.activation.raw);
 p.expected_run={...p.expected_run,id:o.run_id,job_id:o.job_id,head:o.head,stage:o.stage};
 p.root_stage_readback=d.stage_readback.pin;
 p.current_publication_history={
  status:"ACTUAL_ROOT_PUBLICATION_COMPLETE_ORIGINAL_RUN_TERMINAL",
  publisher_invocations:1,actual_native_activations:1,
  activation_receipt:d.publisher_receipt.pin,publisher_entry:d.publisher_entry.pin,publication_result:d.publisher_result.pin,
  initial_stage_checkpoint:o.stage,initial_stage_readback:d.stage_readback.pin,
  actual_activation_parent:o.stage,actual_activation_head:o.head,automatic_retry:false,
  qualification:"Exact Root publication entry and separate result pin authenticate the single actual Native37 origin. The completed data-only gate remains separate, with zero source/type/provider/runtime execution. Original terminal outcome is mixed; no admission is inferred before complete byte observation and Root adoption."
 };
 p.unbound_fields=[];
 p.current_original_evidence={
  run:d.run.pin,jobs:d.jobs.pin,result:d.original_result.pin,inventory:d.original_inventory.pin,custody:d.custody.pin,
  original_log_receipt:d.log_receipt.pin,original_job_log:d.log_receipt.data.log,
  whole_member_readback:d.member_readback.pin,physical_checkpoint:d.physical_readback.data.commit,physical_readback:d.physical_readback.pin,
  complete_original_job_log_requests:1,
  qualification:"Saved Root provenance only. The observer derives the complete source/type/candidate partition from all current original member bytes with every existing gate unchanged."
 };
 p.qualification="Bound prepare-only Native37 observer on actual195/current1130 and exact Root run53257872869/job164929822729. All source/type, byte, command, axiom, partial-partition and numeric native311-runtime gates remain literal. Native32 two outcomes, Native33/35/36 zero-entry histories and Native34 actual adoption remain distinct and unchanged. Completed full Python validation is separate from the original native run. Root alone invokes the awaited observer on complete authenticated current bytes; this binding asserts no admission.";
 const planRaw=JSON.stringify(p,null,2)+"\n",planPin=H.textPin(planRaw);
 const before="const EXPECTED_PLAN="+JSON.stringify(d.unbound_plan.pin)+";",after="const EXPECTED_PLAN="+JSON.stringify(planPin)+";";
 const at=d.unbound_source.raw.indexOf(before);need(at>=0&&d.unbound_source.raw.indexOf(before,at+1)<0,"Sole exact plan-pin edit");
 const sourceRaw=d.unbound_source.raw.slice(0,at)+after+d.unbound_source.raw.slice(at+before.length);
 need(sourceRaw.includes('const suffix="/native311-runtime-'),"Literal numeric runtime protocol");
 const sourcePin=H.textPin(sourceRaw);
 return{
  plan:{raw:planRaw,pin:planPin,data:p},source:{raw:sourceRaw,pin:sourcePin},
  plan_inverse:{schema:"P196_NATIVE37_OBSERVER_BOUND_PLAN_WHOLE_INVERSE_V1",before:d.unbound_plan.pin,after:planPin,before_utf8:d.unbound_plan.raw,after_utf8:planRaw,forward_exact:true,inverse_exact:true,scope:"Only authenticated original/publication bindings, status and provenance. Every unchanged gate, target, restoration, count, budget and history field remains literal."},
  source_inverse:{schema:"P196_NATIVE37_OBSERVER_BOUND_SOURCE_WHOLE_INVERSE_V1",before:d.unbound_source.pin,after:sourcePin,before_utf8:d.unbound_source.raw,after_utf8:sourceRaw,ordered_edits:[{label:"Exact bound plan pin only",at_utf16:at,before,after}],forward_exact:true,inverse_exact:true}
 };
}
