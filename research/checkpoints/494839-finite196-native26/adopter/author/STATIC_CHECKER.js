function checkNative26Adopter(d,H){
 const checks=[],findings=[];const ck=(label,matched)=>{checks.push({label,matched:!!matched});if(!matched)findings.push(label);},eq=(l,a,b)=>ck(l,H.equal(a,b));
 for(const[k,w]of Object.entries(d.documents))eq("Whole bytes "+k,H.textPin(w.raw),w.pin);
 const src=d.source.raw,old=d.oldSource.raw,inv=d.inverse.data,b=d.bindings.data,p=d.plan.data,prior=d.providers.data,ad=d.adoption.data,rat=d.ratification.data,c=d.zeroEntry.data;
 eq("Whole old helper",inv.before_utf8,old);eq("Whole new helper",inv.after_utf8,src);eq("Old helper pin",inv.before,d.oldSource.pin);eq("New helper pin",inv.after,d.source.pin);
 let f=old;for(const e of inv.ordered_edits){eq("Forward edit "+checks.length,f.slice(e.at_utf16,e.at_utf16+e.before.length),e.before);f=f.slice(0,e.at_utf16)+e.after+f.slice(e.at_utf16+e.before.length);}eq("Whole forward",f,src);
 let r=src;for(const e of [...inv.ordered_edits].reverse()){eq("Reverse edit "+checks.length,r.slice(e.at_utf16,e.at_utf16+e.after.length),e.after);r=r.slice(0,e.at_utf16)+e.before+r.slice(e.at_utf16+e.after.length);}eq("Whole inverse",r,old);
 const line=src.split("\n").find(s=>s.startsWith("const NATIVE26_ADOPTION_BINDINGS="));eq("Exact frozen bindings",line,"const NATIVE26_ADOPTION_BINDINGS="+JSON.stringify(b)+";");
 const segment=(s,a,z)=>{const i=s.indexOf(a),j=s.indexOf(z,i);if(i<0||j<=i)throw Error("Missing gate extent");return s.slice(i,j);};
 eq("All original full-type/object/axiom admission gates literal",segment(src,"  for(const c of candidates){","  exact([obs.admitted_source_count"),segment(old,"  for(const c of candidates){","  exact([obs.admitted_source_count"));
 eq("Complete partition gate literal except prior provider count",segment(src,"  const targets=plan.targets","  const candidates=obs.admitted_candidates;"),segment(old,"  const targets=plan.targets","  const candidates=obs.admitted_candidates;").replace(/\b163\b/g,"164"));
 eq("Raw-member byte accounting preserved under exact files-to-rows selector",segment(src,"  const members=new Map()","  const targets=plan.targets"),segment(old,"  const members=new Map()","  const targets=plan.targets").replace("for(const row of rb.files){","for(const row of rb.rows){"));
 eq("Selected complete evidence preservation literal",segment(src,"  const selectedEvidence=targets.map","  const origin=copy(B.origin);"),segment(old,"  const selectedEvidence=targets.map","  const origin=copy(B.origin);"));
 ck("Syntax only",(()=>{try{new Function(src);return true;}catch{return false;}})());
 ck("Source only contains pure data helper entry",src.includes("function buildFinite196Native26Adoption(input){")&&!/\bfetch\s*\(|tools\.|exec_command|activateFinite/.test(src));
 eq("Binding schema",b.schema,"P196_FINITE196_NATIVE26_ADOPTION_BINDINGS_V1");eq("Plan pin",b.plan,d.plan.pin);eq("Observer pin",b.observer,d.observer.pin);eq("Observer schema pin",b.observer_schema,d.observerSchema.pin);
 eq("Prior providers",b.prior_providers,d.providers.pin);eq("Prior consumption",b.prior_consumption,d.current.pin);eq("Prior actual adoption",b.prior_adoption,d.adoption.pin);eq("Prior actual ratification",b.prior_native24_ratification,d.ratification.pin);
 eq("Actual authority schemas",b.parent_schemas,{providers:prior.schema,current:d.current.data.schema,adoption:ad.schema});
 eq("All164 original scopes",prior.providers.length,164);eq("Object bytes",prior.providers.reduce((n,x)=>n+x.object.bytes,0),84910496);eq("Current1084",d.current.data.count,1084);eq("Unique current1084",new Set(d.current.data.excluded_source_ids).size,1084);
 eq("Parent table prior adoption",prior.adoption,d.adoption.pin);eq("Parent table current",prior.current1084,d.current.pin);eq("Immediate retained actual163",prior.retained_actual163,p.baseline.actual163);eq("Actual adoption prior163",ad.prior_actual163,prior.retained_actual163);
 eq("Exact plan baseline",[p.baseline.actual164,p.baseline.current1084,p.baseline.native24_adoption],[d.providers.pin,d.current.pin,d.adoption.pin]);
 eq("Exact current origin",b.origin,{run_id:p.expected_run.id,job_id:p.expected_run.job_id,head:p.expected_run.head,stage:p.expected_run.stage,attempt:1,run_number:1});eq("Frozen same-five counts",b.expected_counts,p.counts);
 for(let i=0;i<p.targets.length;i++)ck("Unconsumed prior identity "+i,!d.current.data.excluded_source_ids.includes(p.targets[i].source.git_blob));
 eq("Prior Native24 actual partition",[ad.source_and_type_admissions.length,ad.consumed.length,ad.rejected_sources.length,ad.uninvoked.length],[1,4,3,0]);
 eq("Prior Native24 dispositions",ad.source_dispositions.map(x=>x.status),["SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_REJECTED","SOURCE_REJECTED","SOURCE_REJECTED"]);
 eq("Prior Native24 correct admitted source",ad.source_and_type_admissions.map(x=>x.source.git_blob),["2a6e81d68cf0830792e3fa01eceb6ca6070f31b2"]);
 eq("Prior Native24 rejected identities",ad.rejected_sources.map(x=>x.source.git_blob),["7306761cdae65e079bc0203e9b3bd061a3b507ac","13ab85e2c86bdb66b610ec7eefcd2ca73f5b729b","f84c7f76c4ba5540df6233a7065c850de3df869e"]);
 eq("Prior Native24 empty uninvoked",ad.uninvoked,[]);ck("No indexing empty prior uninvoked",!src.includes("priorAdoption.uninvoked[0]"));
 eq("Actual Native24 observer accounting",b.prior_native24_observer_execution,ad.observer_execution);
 eq("Native24 data recovery history",b.prior_native24_data_adopter_history,p.prior_actual_authority.native24_data_adopter_history);eq("Native24 exact execution schema",b.prior_native24_data_adopter_history.execution,rat.execution);eq("Native24 data2 complete2 distinct1",[rat.execution.actual_adopter_invocations,rat.execution.complete_adopter_results,rat.execution.distinct_adopter_results],[2,2,1]);
 eq("Resolved history pin",b.prior_native24_data_adopter_history.resolved_history,d.resolvedHistory.pin);eq("Initial uncertainty pin",b.prior_native24_data_adopter_history.initial_uncertainty,d.resolvedHistory.data.initial_history);eq("Original result existed",d.resolvedHistory.data.prior_result_whole_blob_present_before_recovery_write,true);eq("Native24 publication retained",b.prior_native24_publication_history,p.prior_actual_authority.native24_publication_history);
 const oldB=d.oldBindings.data;for(const k of Object.keys(oldB).filter(k=>/^prior_native(16|17|18|19|20|21|22|23)/.test(k)))eq("Literal old history binding "+k,b[k],oldB[k]);
 eq("Separate Native25 zero-entry history",b.prior_native25_zero_entry_history,p.prior_actual_authority.native25_zero_entry_history);eq("Exact zero-entry closure",b.prior_native25_zero_entry_history.closure,d.zeroEntry.pin);eq("No Native25 adoption",c.execution.actual_adopter_invocations,0);
 eq("Zero-entry unchanged authority",c.unchanged_authority,{providers:d.providers.pin,current:d.current.pin,adoption:d.adoption.pin,ratification:d.ratification.pin});eq("Five original uninvoked scopes",c.source_dispositions,p.targets.map(t=>({index:t.index,module:t.module,source:t.source,status:"EXPLICIT_UNINVOKED",consumed:false})));
 ck("No invented Native25 adoption key",!src.includes("native25_adoption")&&!src.includes("NATIVE25_ROOT_ADOPTION"));
 ck("First164 whole rows kept",src.includes('exact(providers.slice(0,164),prior.providers,"first164 complete rows remain literal");'));
 ck("Only real entered identities added",src.includes('exact(ids.length,1084+consumed.length,"only actually consumed fresh identities added");'));
 ck("All actual source/type statuses remain distinct",src.includes('"SOURCE_PASS_TYPE_REJECTED","SOURCE_PASS_TYPE_TIMEOUT"')&&src.includes('"EXPLICIT_UNINVOKED","NO_SOURCE_ENTRY_PRE_ENTRY_FAILURE"'));
 for(const key of ["historical_native11_pre_entry","prior_native12_adoption","prior_held_base_safety_adoption"])eq("Original separate scope "+key,b[key],oldB[key]);
 if(d.binding_phase==="PENDING_ACTUAL_EVIDENCE"){
  eq("Root actual observer peer pending",b.observer_peer,null);for(const k of Object.keys(b.actual_evidence))eq("Actual evidence pending "+k,b.actual_evidence[k],null);eq("Actual observation execution remains pending",b.observer_execution,{actual_observer_invocations:null,complete_results:null,original_job_log_requests:null});
 }else{
  eq("Exact Root observer peer",b.observer_peer,d.observerPeer.pin);
  eq("Exact actual observation",b.actual_evidence.observation,d.observation.pin);eq("Exact actual observer input",b.actual_evidence.observer_input,d.observerInput.pin);eq("Exact full member readback",b.actual_evidence.member_readback,d.memberReadback.pin);eq("Exact custody",b.actual_evidence.custody,d.custody.pin);eq("Exact physical readback",b.actual_evidence.physical_stage_readback,d.physicalReadback.pin);
  eq("Actual observation findings",d.observation.data.findings,[]);eq("Actual observation plan",d.observation.data.plan,d.plan.pin);eq("Actual observation origin",[d.observation.data.run_id,d.observation.data.job_id,d.observation.data.head],[b.origin.run_id,b.origin.job_id,b.origin.head]);
  eq("Current exact observer execution",b.observer_execution,d.observerExecution);
  eq("Current exact original observer receipt",b.actual_evidence.observer_receipt,d.observerReceipt.pin);
  eq("Actual receipt current documents",[d.observerReceipt.data.input,d.observerReceipt.data.result,d.observerReceipt.data.current_member_readback,d.observerReceipt.data.custody,d.observerReceipt.data.physical_readback],[d.observerInput.pin,d.observation.pin,d.memberReadback.pin,d.custody.pin,d.physicalReadback.pin]);
  eq("Actual receipt one original observation",[d.observerReceipt.data.actual_observer_invocations,d.observerReceipt.data.complete_observer_results,d.observerReceipt.data.original_job_log_requests],[1,1,1]);
  ck("Exact actual rows selector",src.includes("for(const row of rb.rows){require(members.has(row.path)"));
  ck("All physical original placements verified",src.includes('for(const row of inv.files)exact(physicalPaths.get(rawPrefix+row.path),row.pin.git_blob,"physical original placement "+row.path);'));
  ck("Complete Root checkpoint identity verified",src.includes('exact(rb.physical_checkpoint,custody.acquisition.physical_checkpoint,"complete Root physical checkpoint identity");'));
 }
 return{schema:"P196_NATIVE26_ADOPTER_STATIC_CHECKS_V1",status:findings.length?"STATIC_FINDINGS":"ALL_STATIC_COMPARISONS_PASS",binding_phase:d.binding_phase,comparisons:checks.length,findings,checks,syntax_only:true,actual_adopter_invocations:0,actual_observer_invocations:0,native_invocations:0,synthetic_replays:0};
}