function checkNative24Adopter(d,H){
 const checks=[],findings=[];const eq=(label,a,b)=>{const ok=H.equal(a,b);checks.push({label,matched:ok});if(!ok)findings.push(label);};
 const b=d.bindings.data,p=d.plan.data,a=d.priorAdoption.data,s=d.source.raw,old=d.oldSource.raw,w=d.inverse.data;
 for(const[k,q]of Object.entries(d.documents))eq("Whole immutable bytes "+k,H.textPin(q.raw),q.pin);
 eq("Whole original source",w.before_utf8,old);eq("Whole derived source",w.after_utf8,s);eq("Original source pin",w.before,d.oldSource.pin);eq("Derived source pin",w.after,d.source.pin);
 let f=old;for(const e of w.ordered_edits){eq("Forward span "+checks.length,f.slice(e.at_utf16,e.at_utf16+e.before.length),e.before);f=f.slice(0,e.at_utf16)+e.after+f.slice(e.at_utf16+e.before.length);}eq("Complete forward reconstruction",f,s);
 let r=s;for(const e of [...w.ordered_edits].reverse()){eq("Inverse span "+checks.length,r.slice(e.at_utf16,e.at_utf16+e.after.length),e.after);r=r.slice(0,e.at_utf16)+e.before+r.slice(e.at_utf16+e.after.length);}eq("Complete reverse reconstruction",r,old);
 const part=(x,start,end)=>{const i=x.indexOf(start),j=x.indexOf(end,i);if(i<0||j<i)throw Error("missing exact region");return x.slice(i,j);};
 eq("Literal hash and UTF8 helpers",old.slice(0,old.indexOf("const NATIVE23_ADOPTION_BINDINGS")),s.slice(0,s.indexOf("const NATIVE24_ADOPTION_BINDINGS")));
 eq("Literal complete admission and axiom gate",part(s,"  const candidates=obs.admitted_candidates;","  const totalProviders="),part(old,"  const candidates=obs.admitted_candidates;","  const totalProviders="));
 eq("Literal selected evidence preservation",part(s,"  const selectedEvidence=targets.map","  const origin=copy(B.origin);"),part(old,"  const selectedEvidence=targets.map","  const origin=copy(B.origin);"));
 const partition=part(s,"  const targets=plan.targets,states=obs.source_dispositions;","  const candidates=obs.admitted_candidates;").replace("obs.restored_providers,163","obs.restored_providers,162").replace("obs.restored_providers===163","obs.restored_providers===162");
 eq("Literal complete and partial disposition gate",partition,part(old,"  const targets=plan.targets,states=obs.source_dispositions;","  const candidates=obs.admitted_candidates;"));
 eq("Exact bindings embedded",s.includes("const NATIVE24_ADOPTION_BINDINGS="+JSON.stringify(b)+";"),true);
 eq("Plan binding",b.plan,d.plan.pin);eq("Observer binding",b.observer,d.observer.pin);eq("Observer schema binding",b.observer_schema,d.observerSchema.pin);if(d.observerPeer){
 eq("Root observer peer binding",b.observer_peer,d.observerPeer.pin);
 for(const[k,q]of [["source",d.observer],["plan",d.plan],["schema",d.observerSchema]])eq("Root reviewed "+k,d.observerPeer.data.subject[k],q.pin);
 eq("Root observer peer findings",d.observerPeer.data.findings,[]);
 }else{eq("Pending peer only in preparation",d.mode,"PREPARATION");eq("Pending exact Root observer peer",b.observer_peer,null);}

 eq("Prior provider binding",b.prior_providers,d.providers.pin);eq("Prior consumption binding",b.prior_consumption,d.current.pin);eq("Prior adoption binding",b.prior_adoption,d.priorAdoption.pin);
 eq("Prior schemas",b.parent_schemas,{providers:d.providers.data.schema,current:d.current.data.schema,adoption:a.schema});
 eq("Exact prior count",[d.providers.data.providers.length,d.providers.data.counts.providers,d.providers.data.counts.total_object_bytes],[163,163,84608296]);
 eq("Exact prior consumption",[d.current.data.count,d.current.data.excluded_source_ids.length,new Set(d.current.data.excluded_source_ids).size],[1080,1080,1080]);
 eq("Exact prior table parent",d.providers.data.retained_actual162,p.baseline.actual162);eq("Exact prior adoption parent",a.prior_actual162,d.providers.data.retained_actual162);
 eq("Exact prior table authority",d.providers.data.adoption,d.priorAdoption.pin);eq("Exact prior ledger authority",d.providers.data.current1080,d.current.pin);
 eq("Immediate Native23 observer1 accounting",b.prior_native23_observer_execution,a.observer_execution);eq("Immediate Native23 ratification",b.prior_native23_ratification,p.prior_actual_authority.ratification);
 eq("Retained Native17 accounting",b.prior_native17_observer_execution,a.prior_native17_observer_execution);eq("Retained Native17 ratification",b.prior_native17_ratification,a.prior_native17_ratification);
 eq("Retained Native18 accounting",b.prior_native18_observer_execution,a.prior_native18_observer_execution);eq("Retained Native18 ratification",b.prior_native18_ratification,a.prior_native18_ratification);
 eq("Retained Native19 accounting",b.prior_native19_observer_execution,a.prior_native19_observer_execution);eq("Retained Native19 ratification",b.prior_native19_ratification,a.prior_native19_ratification);
 eq("Retained Native20 accounting",b.prior_native20_observer_execution,a.prior_native20_observer_execution);eq("Retained Native20 ratification",b.prior_native20_ratification,a.prior_native20_ratification);
 eq("Retained Native21 accounting",b.prior_native21_observer_execution,a.prior_native21_observer_execution);eq("Retained Native21 ratification",b.prior_native21_ratification,a.prior_native21_ratification);
 eq("Retained Native22 accounting",b.prior_native22_observer_execution,a.prior_native22_observer_execution);eq("Retained Native22 ratification",b.prior_native22_ratification,a.prior_native22_ratification);
 eq("Native23 exact prior partition counts",[a.source_and_type_admissions.length,a.consumed.length,a.rejected_sources.length,a.uninvoked.length],[1,2,1,1]);
 eq("Native23 admitted Row25 identity",a.source_and_type_admissions.map(r=>r.source.git_blob),["4f0cafe32f7def1630d78e89a76d91d9431aa563"]);
 eq("Native23 complete prior dispositions",a.source_dispositions.map(r=>r.status),["SOURCE_REJECTED","EXPLICIT_UNINVOKED","SOURCE_AND_TYPE_PASS_CANDIDATE"]);
 eq("Native23 rejected old TwoCell",a.rejected_sources[0].source.git_blob,"2151affd8d3aab0393bd4a2a0f0189010e9ea305");
 eq("Native23 uninvoked Primitive",a.uninvoked[0].source.git_blob,"7306761cdae65e079bc0203e9b3bd061a3b507ac");
 for(const k of ["unresolved_sources","no_source_entry"])eq("Native23 historical empty scope "+k,a[k],[]);
 eq("Exact prior Native23 publication accounting",b.prior_native23_publication_history,p.prior_actual_authority.native23_publication_history);
 eq("Distinct prior publication calls and actual activation",[b.prior_native23_publication_history.publisher_invocations,b.prior_native23_publication_history.actual_native_activations],[2,1]);
 eq("Prior publication history preserved in output",s.includes("prior_native23_publication_history:copy(B.prior_native23_publication_history),"),true);
 eq("Exact current custody field remains inherited",s.includes("custody.physical_checkpoint"),true);
 eq("Retained Native16 observer2 accounting",b.prior_native16_observer_execution,a.prior_native16_observer_execution);eq("Retained Native16 history",b.prior_native16_observer_history.error_history,a.prior_native16_observer_error_history);eq("Retained Native16 ratification",b.prior_native16_observer_history.ratification,a.prior_native16_ratification);
 eq("Held BaseSafety separate admission",b.prior_held_base_safety_adoption,p.held_base_safety_actual_authority.adoption);eq("Held zero new consumption",p.held_base_safety_actual_authority.source_consumption_delta,0);eq("Native11 zero-entry history",b.historical_native11_pre_entry,p.historical_native11_pre_entry);
 eq("Fixed four-source counts",b.expected_counts,p.counts);eq("Fixed original identity",b.origin,{run_id:p.expected_run.id,job_id:p.expected_run.job_id,head:p.expected_run.head,stage:p.expected_run.stage,attempt:1,run_number:1});
 eq("First163 output invariant",s.includes('exact(providers.slice(0,163),prior.providers,"first163 complete rows remain literal");'),true);
 eq("Actual-source-consumption derived total",s.includes('exact(ids.length,1080+consumed.length,"only actually consumed fresh identities added");'),true);
 eq("Fail-closed actual peer",s.includes('require(pinOK(B.observer_peer),"final Root observer peer is bound");'),true);
 eq("Fail-closed actual evidence",s.includes('for(const k of ["observation","observer_input","member_readback","custody","physical_stage_readback"])require(pinOK(B.actual_evidence[k]),"final actual evidence pin "+k);'),true);
 if(d.mode==="PREPARATION"){for(const k of ["observation","observer_input","member_readback","custody","physical_stage_readback","physical_commit"])eq("Pending actual evidence "+k,b.actual_evidence[k],null);eq("Reported raw tree only",b.actual_evidence.raw_tree,d.reportedRawTree);eq("Actual execution unbound",b.observer_execution,{actual_observer_invocations:null,complete_results:null,original_job_log_requests:null});}
 let parses=false;try{new Function(s);parses=true;}catch{}eq("Syntax only",parses,true);
 return {schema:"P196_FINITE196_NATIVE24_ADOPTION_STATIC_CHECKS_V1",status:findings.length?"STATIC_FINDINGS":"ALL_STATIC_COMPARISONS_PASS",mode:d.mode,comparisons:checks.length,findings,checks,actual_adopter_invocations:0,actual_observer_invocations:0,native_invocations:0,syntax_only:true,synthetic_replays:0};
}