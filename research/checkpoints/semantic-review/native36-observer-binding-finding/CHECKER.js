function checkNative36ObserverBinding(I,H){
 const checks=[],eq=(n,a,b)=>checks.push({name:n,ok:H.equal(a,b)}),ck=(n,b)=>checks.push({name:n,ok:b===true});
 const R=I.records,M=JSON.parse(R.manifest.full_utf8),A=JSON.parse(R.adoption.full_utf8),T=JSON.parse(R.ratification.full_utf8),E=JSON.parse(R.entry.full_utf8),O=JSON.parse(R.result.full_utf8),Q=JSON.parse(R.receipt.full_utf8),C=R.controller.full_utf8,B=R.builder.full_utf8;
 for(const[k,r]of Object.entries(R))eq("whole_record."+k,H.textPin(r.full_utf8),r.pin);
 const source=R.observer_source.pin,result=R.result.pin;
 eq("manifest.actual_result_misbinding",M.baseline.native34_observer,result);
 eq("entry.source_exact",E.source,source);eq("adoption.observer_source",A.observer,source);eq("ratification.observer_source",T.observer.source,source);
 ck("source_result_distinct",!H.equal(source,result));
 eq("manifest.entry",M.baseline.native34_observer_entry,R.entry.pin);eq("manifest.receipt",M.baseline.native34_observer_actual_receipt,R.receipt.pin);
 eq("receipt.entry",Q.entry,R.entry.pin);eq("receipt.result",Q.result,result);eq("adoption.observer_result",A.observer_result,result);eq("ratification.observer_result",T.observer.result,result);
 eq("ratification.entry",T.observer.entry,R.entry.pin);eq("ratification.receipt",T.observer.receipt,R.receipt.pin);
 const old='native34_observer:"prior_observation"',fixed='native34_observer:"prior_observer"';
 eq("builder.misbound_selector_once",B.split(old).length-1,1);eq("builder.correct_selector_absent",B.split(fixed).length-1,0);
 const proposed=B.replace(old,fixed);
 eq("builder.proposed_selector_once",proposed.split(fixed).length-1,1);eq("builder.proposed_reverse_literal",proposed.replace(fixed,old),B);
 const sourceLine='observer_entry34["source"] == adoption34["observer"] == m["baseline"]["native34_observer"]';
 ck("controller.actual_source_comparison",C.includes(sourceLine));
 ck("controller.separate_result_load",C.includes('observation34 = json.loads(get_blob(adoption34["observer_result"]))'));
 ck("controller.separate_result_comparison",C.includes('observer_receipt34["result"] == adoption34["observer_result"]'));
 const bad=H.equal(E.source,A.observer)&&H.equal(A.observer,M.baseline.native34_observer);
 const good=H.equal(E.source,A.observer)&&H.equal(A.observer,source);
 eq("source_chain.current_manifest_false",bad,false);eq("source_chain.corrected_selector_true",good,true);
 eq("result_chain.remains_true",H.equal(Q.result,A.observer_result)&&H.equal(A.observer_result,result),true);
 const literal=(prefix)=>{const start=C.indexOf(prefix);if(start<0)throw Error(prefix);const tail=C.slice(start+prefix.length),end=tail.indexOf('""")');if(end<0)throw Error("literal end");return JSON.parse(tail.slice(0,end));};
 eq("controller.literal_entry",literal('observer_entry34 == json.loads(r"""'),E);
 eq("controller.literal_receipt",literal('observer_receipt34 == json.loads(r"""'),Q);
 eq("controller.literal_ratification_observer",literal('ratification34["observer"] == json.loads(r"""'),T.observer);
 for(const[field,adoptKey,manifestKey]of [["plan","observer_plan","native34_observer_plan"],["input","observer_input","native34_observer_input"],["Root_peer","observer_peer","native34_observer_peer"]]){
  eq("observer_current."+field+".adoption",E[field],A[adoptKey]);eq("observer_current."+field+".manifest",E[field],M.baseline[manifestKey]);
 }
 eq("observer_current.whole_member_readback",E.whole_member_readback,M.baseline.native34_member_readback);
 eq("observer_receipt.exact_once",[Q.actual_observer_invocations,Q.completed_observer_invocations,Q.valid_observations],[1,1,1]);
 eq("observation.status",O.status,"VERIFIED_COMPLETE_PARTITION_WITH_ADMISSION_CANDIDATES");
 eq("observation.comparisons",O.comparisons,826);eq("observation.findings",O.findings,[]);
 eq("observation.whole_batch",[O.complete_batch,O.all_current_members_read],[true,true]);
 eq("observation.original_counts",[O.restored_providers,O.selected_sources,O.current_member_count],[192,5,64]);
 eq("observation.admission_counts",[O.admitted_source_count,O.admitted_full_types,O.admitted_ordered_audits],[3,7,7]);
 eq("observation.source_dispositions",O.source_dispositions,A.source_dispositions);
 const failures=checks.filter(x=>!x.ok);
 return {schema:"P196_NATIVE36_OBSERVER_BINDING_STATIC_FINDING_CHECKS_V1",comparisons:checks.length,checks,checker_findings:failures,binding_finding:{id:"native34_observer_source_result_role_mismatch",current_manifest_value:result,required_source:source,current_selector:"prior_observation",required_selector:"prior_observer",current_source_conjunct:false,proposed_source_conjunct:true,result_conjunct_unchanged:true,scope:"This is the exact current34 observer branch only, not a full validate_inputs execution."},actual_calls:0,native_invocations:0,provider_executions:0,controller_executions:0};
}