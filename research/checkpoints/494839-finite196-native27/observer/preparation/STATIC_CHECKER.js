function checkNative27ObserverPreparation(d,H){
 const checks=[],eq=H.equal,must=(v,label)=>{checks.push({label,matched:!!v});if(!v)throw Error("Observer preparation: "+label);};
 for(const [key,w] of Object.entries(d))if(w&&typeof w.raw==="string"&&w.pin)must(eq(H.textPin(w.raw),w.pin),"Complete immutable document "+key);
 const p=d.plan.data,m=d.manifest.data,a=d.native26_adoption.data,old=d.prior_plan.data;
 const rebuilt=Function(d.builder.raw+";return buildNative27ObserverPlan;")()(d,H);must(eq(rebuilt,p),"Complete plan reproduced from current authority and frozen controls");
 must(p.schema==="P196_FINITE196_NATIVE27_OBSERVER_PLAN_V1"&&p.status==="PREPARATORY_UNBOUND_ORIGINAL_IDENTITIES_NO_ACTUAL_OBSERVATION","Explicit prepare-only plan status");
 must(eq(p.counts,{copied_providers:168,copied_object_bytes:86736088,new_sources:5,source_bytes:112312,drivers:5,driver_bytes:10129,public_types:10,ordered_audits:10}),"Exact current168 and five-source counts");
 must(eq(p.targets,m.build_order)&&eq(p.baseline,m.baseline)&&p.excluded_source_count===1089,"Exact manifest targets/baseline/current1089");
 must(eq([p.frozen.controller,p.frozen.manifest,p.frozen.workflow],[d.controller.pin,d.manifest.pin,d.workflow.pin]),"Exact frozen controller/manifest/workflow");
 const unbound=["frozen.control_peer","frozen.release","frozen.activation","original_activation.stage_commit","original_activation.peer","original_activation.release","expected_run.id","expected_run.head","expected_run.stage","expected_run.job_id","root_stage_readback"];
 must(eq(p.unbound_fields,unbound)&&unbound.every(path=>path.split(".").reduce((v,k)=>v[k],p)===null),"Every actual origin and pending Root control binding is null");
 must(p.expected_run.attempt===1&&p.expected_run.run_number===1&&p.expected_run.source_step==="Copy168 exact existing objects and verify frozen fresh Lean sources","Frozen first-run and source-step metadata");
 must(eq(p.expected_inputs_verified,{manifest:d.manifest.pin,baseline:m.baseline,verified:m.build_order.map(t=>({module:t.module,source:t.source,driver:t.public_type_audit.source,API:t.api,peer:t.peer})),counts:m.counts,excluded_source_count:1089,prior_qualification_scope_unchanged:true,old_source_type_provider_invocations:0,old_original_endpoint_requests:0}),"Exact expected INPUTS_VERIFIED projection");
 must(p.expected_restore.providers.length===168&&eq(p.expected_restore.providers.slice(0,164),old.expected_restore.providers),"Complete first164 restoration projections literal");
 for(const [i,row] of d.actual168.data.providers.entries()){
  const expected={module:row.module,source:row.source,object:row.object,imports:row.imports,qualification:Object.fromEntries(["status","kind","qualification"].filter(k=>Object.prototype.hasOwnProperty.call(row,k)).map(k=>[k,row[k]])),provider_compiler_invocations:0,prior_type_reexecutions:0};
  must(eq(p.expected_restore.providers[i],expected),"Exact current provider restoration scope "+i);
 }
 must(p.expected_restore.providers.reduce((n,r)=>n+r.object.bytes,0)===86736088&&p.expected_restore.provider_count===168&&p.expected_restore.object_bytes===86736088&&eq(p.expected_restore.authority,m.baseline),"Complete restored provider/object byte totals and authority");
 must(eq([p.expected_runtime,p.allowed_axioms,p.original_hash_utf8_helpers,p.official_sdk_modules,p.limits],[old.expected_runtime,old.allowed_axioms,old.original_hash_utf8_helpers,old.official_sdk_modules,old.limits]),"Runtime/axiom/hash/SDK/limit contracts literal");
 must(eq([p.historical_native11_pre_entry,p.held_base_safety_actual_authority],[old.historical_native11_pre_entry,old.held_base_safety_actual_authority]),"Historical zero-entry and distinct held source/type origins literal");
 const q=p.prior_actual_authority;
 must(eq([q.adoption,q.ratification,q.observer,q.observer_plan,q.observation],[d.native26_adoption.pin,d.native26_ratification.pin,a.observer,a.observer_plan,a.observer_result]),"Actual Native26 qualified authority identity");
 must(eq([q.comparisons,q.findings,q.actual_observer_invocations,q.complete_results,q.original_job_log_requests,q.source_and_type_admissions,q.consumed],[915,0,1,1,1,4,5]),"Exact Native26 original execution and partition counts");
 must(eq([q.rejected_sources,q.uninvoked,q.unresolved_sources,q.no_source_entry],[a.rejected_sources,[],[],[]]),"Actual consumed rejection and explicit empty uninvoked retained");
 for(const key of ["native24_publication_history","native24_data_adopter_history","native25_zero_entry_history","native23_publication_history","prior_native16_observer_error_history"])must(eq(q[key],old.prior_actual_authority[key]),"Exact historical scope "+key);
 for(const n of [23,22,21,20,19,18,17,16])for(const suffix of ["observer_execution","ratification"])must(eq(q["prior_native"+n+"_"+suffix],old.prior_actual_authority["prior_native"+n+"_"+suffix]),"Literal prior native"+n+" "+suffix);
 must(eq(q.prior_native24_observer_execution,a.prior_native24_observer_execution)&&eq(q.prior_native24_ratification,d.native26_ratification.data.prior.ratification),"Prior Native24 original observer and ratification");
 must(q.native26_data_adopter_history.actual_adopter_invocations===1&&q.native26_data_adopter_history.complete_adopter_results===1&&q.native26_data_adopter_history.distinct_adopter_results===1&&eq(q.native26_data_adopter_history.receipt,d.native26_adopter_receipt.pin),"Exact current one data-adopter result");
 const oldPlanLine=d.prior_source.raw.match(/^const EXPECTED_PLAN=.+$/m)[0];
 const normalized=d.source.raw.replaceAll("observeFinite196Native27","observeFinite196Native26").replaceAll("NATIVE27","NATIVE26").replaceAll("native27","native26").replace(/^const EXPECTED_PLAN=.+$/m,oldPlanLine);
 must(normalized===d.prior_source.raw,"Entire source/type/object/axiom/complete/partial/blocked/unknown/zero-entry observer gate literal");
 must(d.source.raw.match(/^const EXPECTED_PLAN=.+$/m)[0]==="const EXPECTED_PLAN="+JSON.stringify(d.plan.pin)+";","Exact immutable plan binding");
 for(const [key,before,after] of [["source_inverse",d.prior_source,d.source],["plan_inverse",d.prior_plan,d.plan],["schema_inverse",d.prior_schema,d.schema]]){
  const inv=d[key].data;must(inv.before_utf8===before.raw&&inv.after_utf8===after.raw&&eq(inv.before,before.pin)&&eq(inv.after,after.pin),"Complete inverse endpoints "+key);
  let fw=inv.before_utf8,rv=inv.after_utf8;
  for(const [i,e] of inv.ordered_edits.entries()){must(fw.slice(e.at_utf16,e.at_utf16+e.before.length)===e.before,"Exact forward "+key+" "+i);fw=fw.slice(0,e.at_utf16)+e.after+fw.slice(e.at_utf16+e.before.length);}
  for(const [i,e] of [...inv.ordered_edits].reverse().entries()){must(rv.slice(e.at_utf16,e.at_utf16+e.after.length)===e.after,"Exact reverse "+key+" "+i);rv=rv.slice(0,e.at_utf16)+e.before+rv.slice(e.at_utf16+e.after.length);}
  must(fw===after.raw&&rv===before.raw,"Whole roundtrip "+key);
 }
 const s=d.schema.data;
 must(eq([s.source,s.plan,s.counts],[d.source.pin,d.plan.pin,p.counts])&&s.entry_point==="await observeFinite196Native27(planRaw,input,readMember)","Complete source/plan/schema imported interface");
 must(eq([s.root_custody.run_id,s.root_custody.job_id,s.root_custody.head],[null,null,null]),"No invented Root custody origins");
 for(const key of ["outcomes","admission_contract","partial_contract","activation_encoding","readMember","jobs_metadata_contract","historical_native11_pre_entry","held_base_safety_actual_authority"])must(eq(s[key],d.prior_schema.data[key]),"Inherited external evidence contract "+key);
 must(s.structure_projection_count_contract.current_order.every(v=>v===0)&&p.targets.every(t=>t.public_type_audit.structure_field_count===0),"Literal dynamic zero structure-field expectations");
 new Function(d.source.raw);must(true,"Syntax-only source construction; entry never invoked");
 new Function(d.builder.raw);must(true,"Syntax-only pure plan builder");
 return{schema:"P196_NATIVE27_OBSERVER_PREPARATION_CHECKS_V1",status:"CLOSED_UNBOUND_PREPARATION_ONLY",subject:{source:d.source.pin,plan:d.plan.pin,schema:d.schema.pin},comparisons:checks.length,checks,findings:[],source_regions:d.source_inverse.data.ordered_edits.length,unbound_fields:p.unbound_fields,execution:{actual_observer_invocations:0,actual_adopter_invocations:0,original_endpoint_requests:0,native_invocations:0,activation_invocations:0,ref_actions:0}};
}
