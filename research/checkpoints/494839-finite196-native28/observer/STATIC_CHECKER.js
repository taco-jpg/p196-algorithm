function checkNative28ObserverBinding(d,H){
 const records=[],eq=H.equal,ck=(label,matched)=>{records.push({label,matched:!!matched});if(!matched)throw Error(label);};
 for(const [k,w]of Object.entries(d))if(w&&typeof w.raw==="string"&&w.pin)ck("Whole immutable "+k,eq(H.textPin(w.raw),w.pin));
 const p=d.plan.data,prep=d.prep_plan.data,a=d.activation.data,r=d.activation_receipt.data,o=d.origin.data,s=d.schema.data;
 const expected=JSON.parse(d.prep_plan.raw);
 expected.status="FROZEN_CURRENT_NATIVE28_ORIGINAL_IDENTITIES_COMPLETE_TERMINAL_EVIDENCE_PENDING";
 expected.frozen.control_peer=d.control_peer.pin;expected.frozen.release=d.release.pin;expected.frozen.activation=d.activation.pin;
 expected.original_activation=a;Object.assign(expected.expected_run,{id:o.run,head:o.head,stage:o.stage,job_id:o.job});expected.unbound_fields=[];expected.root_stage_readback=d.stage_readback.pin;
 ck("Only exact final origin/status fields changed",eq(expected,p));
 ck("Bound first run/job/head/stage",p.expected_run.id===53219481196&&p.expected_run.job_id===164806450518&&p.expected_run.head==="cc8b5a0ca4778b517199484dc3156aeabc707fb2"&&p.expected_run.stage==="76977dad85e0e41d646cf8c24b7e1bb6b6ac535a"&&p.expected_run.attempt===1&&p.expected_run.run_number===1);
 ck("Exact frozen source six",eq(p.targets,d.manifest.data.build_order)&&eq(p.counts,prep.counts)&&p.counts.new_sources===6&&p.counts.public_types===16&&p.counts.ordered_audits===16);
 ck("Root control peer exact current subjects",d.control_peer.data.status==="CLOSED_COMPACT_FINITE196_NATIVE28_CONTROL"&&d.control_peer.data.comparisons===1258&&d.control_peer.data.findings.length===0&&eq(d.control_peer.data.subject,{manifest:d.manifest.pin,controller:d.controller.pin,workflow:d.workflow.pin,publisher:d.publisher.pin}));
 ck("Flat release exact consumer fields",d.release.data.status==="ROOT_RELEASED_FIXED_FRESH_SOURCE_NATIVE_BATCH"&&eq(d.release.data.controller,d.controller.pin)&&eq(d.release.data.manifest,d.manifest.pin)&&eq(d.release.data.workflow,d.workflow.pin)&&eq(d.release.data.peer,d.control_peer.pin));
 ck("Original activation complete semantics",eq(a,p.original_activation)&&a.stage_commit===o.stage&&eq(a.controller,d.controller.pin)&&eq(a.manifest,d.manifest.pin)&&eq(a.workflow,d.workflow.pin)&&eq(a.peer,d.control_peer.pin)&&eq(a.release,d.release.pin));
 ck("Original activation exact selected counts",a.source_count===6&&a.full_public_type_count===16&&a.ordered_audit_count===16&&a.automatic_retry_allowed===false&&a.prior_provider_compiler_invocations_authorized===0);
 ck("Actual first publisher receipt",r.schema==="P196_FINITE196_NATIVE28_ACTUAL_ACTIVATION_RECEIPT_V1"&&r.status==="ACTUAL_FIRST_PUBLICATION_CAS_SUCCEEDED"&&r.publisher_invocations===1&&r.actual_native_activations===1&&eq(r.publisher,d.publisher.pin)&&eq(r.peer,d.control_peer.pin)&&eq(r.release,d.release.pin)&&eq(r.result,d.publisher_result.pin)&&r.head===o.head&&r.parent===o.stage&&eq(r.activation,d.activation.pin)&&d.publisher_result.data.commit===o.head&&d.publisher_result.data.parent===o.stage&&eq(d.publisher_result.data.activation,d.activation.pin)&&d.publisher_result.data.ref.success===true&&d.publisher_result.data.checks===6&&r.automatic_retry===false&&r.old_endpoint_requests===0);
 ck("Physical source stage exact",r.parent===o.stage&&eq(r.stage_readback,d.stage_readback.pin)&&d.stage_readback.data.commit===o.stage&&d.stage_readback.data.status==="ALL_PATHS_MATCH"&&d.stage_readback.data.paths===96&&d.stage_readback.data.mismatches===0);
 ck("No remaining origin placeholders",p.unbound_fields.length===0&&[p.frozen.control_peer,p.frozen.release,p.frozen.activation,p.expected_run.id,p.expected_run.job_id,p.expected_run.head,p.expected_run.stage,p.root_stage_readback].every(v=>v!==null));
 const unchanged=Object.keys(prep).filter(k=>!["status","frozen","original_activation","expected_run","unbound_fields","root_stage_readback"].includes(k));
 for(const k of unchanged)ck("Literal prepared plan field "+k,eq(p[k],prep[k]));
 const restored=p.expected_restore;
 ck("Complete171 copied rows and objectB",restored.providers.length===171&&restored.object_bytes===88723552&&restored.providers.reduce((n,x)=>n+x.object.bytes,0)===88723552);
 ck("Native24 reset history retained",eq(p.prior_actual_authority.native24_data_adopter_history,prep.prior_actual_authority.native24_data_adopter_history));
 ck("Native25 zero-entry/no-adoption retained",eq(p.prior_actual_authority.native25_zero_entry_history,prep.prior_actual_authority.native25_zero_entry_history));
 ck("Native27 current execution retained",p.prior_actual_authority.actual_observer_invocations===1&&p.prior_actual_authority.complete_results===1&&p.prior_actual_authority.native27_data_adopter_history.actual_adopter_invocations===1);
 const oldLine=d.prep_source.raw.match(/^const EXPECTED_PLAN=.+$/m)[0],newLine="const EXPECTED_PLAN="+JSON.stringify(d.plan.pin)+";";
 ck("Single source change binds exact plan",d.source.raw===d.prep_source.raw.replace(oldLine,newLine));
 const normalized=d.source.raw.replaceAll("observeFinite196Native28","observeFinite196Native27").replaceAll("NATIVE28","NATIVE27").replaceAll("native28","native27").replace(/^const EXPECTED_PLAN=.+$/m,d.prior_source.raw.match(/^const EXPECTED_PLAN=.+$/m)[0]);
 ck("Complete prior observer executable gate remains literal",normalized===d.prior_source.raw);
 const es=JSON.parse(d.prep_schema.raw);es.source=d.source.pin;es.plan=d.plan.pin;Object.assign(es.root_custody,{run_id:o.run,job_id:o.job,head:o.head});es.readiness="Exact original controls/run/job/head/activation-parent identities are bound. Terminal originals, authenticated custody and full member bytes remain pending Root acquisition and actual observation. No admission or current outcome is asserted.";
 ck("Only final schema pin/origin/readiness changes",eq(es,s));
 for(const k of ["outcomes","admission_contract","partial_contract","activation_encoding","readMember","jobs_metadata_contract","historical_native11_pre_entry","held_base_safety_actual_authority"])ck("Literal full evidence gate "+k,eq(s[k],d.prior_schema.data[k]));
 for(const [key,before,after]of [["binding_inverse",d.prep_source,d.source],["plan_binding_inverse",d.prep_plan,d.plan],["schema_binding_inverse",d.prep_schema,d.schema],["source_inverse",d.prior_source,d.source],["plan_inverse",d.prior_plan,d.plan],["schema_inverse",d.prior_schema,d.schema]]){
  const v=d[key].data;ck("Whole inverse endpoints "+key,eq(v.before,before.pin)&&eq(v.after,after.pin)&&v.before_utf8===before.raw&&v.after_utf8===after.raw);
  let forward=v.before_utf8,reverse=v.after_utf8;
  for(const [i,e]of v.ordered_edits.entries()){ck("Forward "+key+" "+i,forward.slice(e.at_utf16,e.at_utf16+e.before.length)===e.before);forward=forward.slice(0,e.at_utf16)+e.after+forward.slice(e.at_utf16+e.before.length);}
  for(const [i,e]of [...v.ordered_edits].reverse().entries()){ck("Reverse "+key+" "+i,reverse.slice(e.at_utf16,e.at_utf16+e.after.length)===e.after);reverse=reverse.slice(0,e.at_utf16)+e.before+reverse.slice(e.at_utf16+e.after.length);}
  ck("Whole roundtrip "+key,forward===after.raw&&reverse===before.raw);
 }
 ck("Inherited preparation exact closed332",d.prep_checks.data.comparisons===332&&d.prep_checks.data.findings.length===0&&eq(d.prep_checks.data.subject,{source:d.prep_source.pin,plan:d.prep_plan.pin,schema:d.prep_schema.pin}));
 new Function(d.source.raw);ck("Syntax only; actual observer entry never invoked",true);
 return{schema:"P196_NATIVE28_OBSERVER_BOUND_STATIC_CHECKS_V1",status:"CLOSED_BOUND_CURRENT_ORIGIN_NATIVE_EVIDENCE_PENDING",subject:{source:d.source.pin,plan:d.plan.pin,schema:d.schema.pin},comparisons:records.length,inherited_comparisons:332,records,findings:[],scope:{source_gate:"literal",actual_observer_invocations:0,actual_adopter_invocations:0,native_invocations:0,original_endpoint_requests:0,activation_invocations:0,ref_actions:0}};
}