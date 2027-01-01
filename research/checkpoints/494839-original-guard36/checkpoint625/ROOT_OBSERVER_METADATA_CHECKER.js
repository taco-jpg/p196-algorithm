function reviewObserver36Metadata(H,x){
 const checks=[],eq=(label,a,b)=>checks.push({label,ok:H.equal(a,b)}),ok=(label,v)=>checks.push({label,ok:!!v});
 const {api:a,index:i,schema:s,plan:p,pins,delivery,control:c}=x;
 for(const [field,key]of [["source","source"],["expected_plan","plan"],["input_schema","schema"]]){eq("API subject "+field,a.subject[field],pins[key]);eq("INDEX subject "+field,i.subject[field],pins[key]);}
 eq("INDEX exact API",i.API,pins.API);eq("INDEX freeze",i.freeze,pins.freeze);eq("schema exact plan",s.expected_plan,pins.plan);
 for(const k of["controller","authority","workflow"]){eq("API frozen "+k,a.current_control[k],pins[k]);eq("control peer frozen "+k,c.subject[k],pins[k]);}
 for(const k of["manifest","selection","interface"]){eq("API input "+k,a.current_control[k],pins[k]);eq("control peer input "+k,c.subject[k],pins[k]);}
 eq("API freeze",a.current_control.freeze,pins.freeze);eq("control peer freeze",c.subject.Root_freeze,pins.freeze);
 eq("API primary checker",a.independent_review.checker,pins.primary_checker);eq("API primary checks",a.independent_review.checks,pins.primary_checks);eq("API336 comparisons",a.independent_review.comparisons,336);eq("API no findings",a.independent_review.findings,0);eq("INDEX primary checks",i.Root_primary_checks,pins.primary_checks);
 eq("API new history cases",a.focused_synthetic.Root_new_history_reader_results,pins.history_cases);eq("API exact history harness",a.focused_synthetic.Root_new_history_reader_harness,pins.history_harness);eq("INDEX new cases",i.Root_new_history_cases,pins.history_cases);eq("six new cases passed",a.focused_synthetic.Root_new_history_reader_passed,6);
 eq("old case reruns0",a.focused_synthetic.old_case_reruns,0);eq("actual36 observer calls0",a.execution.actual_guard36_observer_calls,0);
 for(const[k,v]of Object.entries({providers:58,object_bytes:38653904,targets:19,source_bytes:232310,driver_bytes:99038,full_types:75,ordered_audits:61,excluded_source_ids:960,new_provider_copy_helpers:0}))eq("scope "+k,a.scope[k],v);
 eq("all20 author delivery paths",delivery.length,20);for(const r of delivery)ok("whole payload "+r.path,r.ok);
 ok("control peer closed",c.status==="CLOSED_CURRENT_WHOLE_CONTROL_EXACT_ROOT_FREEZE_AND_CANONICAL_DELIVERY");eq("control peer907 total",c.verification.total_including_separately_closed_correction,907);eq("control peer findings0",c.verification.open_findings,0);
 eq("control exact author API",c.current_delivery.API,pins.control_API);eq("control exact author map",c.current_delivery.MAP,pins.control_map);eq("control exact author append",c.current_delivery.APPEND,pins.control_append);eq("control exact publisher",c.publisher.source,pins.publisher);eq("control exact publisher inverse",c.publisher.whole_inverse,pins.publisher_inverse);
 return{schema:"P196_ROOT_OBSERVER36_FINAL_METADATA_DELIVERY_CHECKS_V1",status:checks.every(c=>c.ok)?"CLOSED_FINAL_METADATA_AND_DELIVERY":"FINDINGS",comparisons:checks.length,checks,findings:checks.filter(c=>!c.ok),actual36_invocations:0};
}