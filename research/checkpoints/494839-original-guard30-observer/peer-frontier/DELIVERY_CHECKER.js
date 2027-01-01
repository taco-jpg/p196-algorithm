function joinObserver30Delivery(d,H){
 const checks=[];const ck=(label,ok)=>checks.push({label,ok:!!ok}),eq=(label,a,b)=>ck(label,H.equal(a,b));
 const at=(o,p)=>p.reduce((x,k)=>x[k],o);
 const I=d.planInverse;eq("plan inverse base",I.before,d.pins.parentPlan);eq("plan inverse output",I.after,d.pins.plan);eq("twenty whole plan field deltas",I.changes.length,20);
 let v=JSON.parse(d.parentPlanRaw);
 for(let j=0;j<I.changes.length;j++){const r=I.changes[j],o=at(v,r.path.slice(0,-1)),k=r.path.at(-1);eq("plan old presence "+j,Object.hasOwn(o,k),r.before_present);if(r.before_present)eq("plan old value "+j,o[k],r.before);if(r.after_present)o[k]=r.after;else delete o[k];}
 eq("whole plan forward exact UTF8",JSON.stringify(v,null,2)+"\n",d.planRaw);
 for(let j=I.changes.length-1;j>=0;j--){const r=I.changes[j],o=at(v,r.path.slice(0,-1)),k=r.path.at(-1);eq("plan inverse current presence "+j,Object.hasOwn(o,k),r.after_present);if(r.after_present)eq("plan inverse current value "+j,o[k],r.after);if(r.before_present)o[k]=r.before;else delete o[k];}
 eq("whole plan reverse exact UTF8",JSON.stringify(v,null,2)+"\n",d.parentPlanRaw);
 const a=d.api,ix=d.index,h=d.handoff,p=d.plan;
 for(const [k,v]of [["source",d.pins.source],["plan",d.pins.plan],["input_contract",d.pins.schema]])eq("API current subject "+k,a.subject[k],v);
 eq("API current entry",a.subject.entry_point,"observeOriginalGuard30");
 for(const [k,v]of [["source",d.pins.parentSource],["plan",d.pins.parentPlan],["api",d.pins.parentApi],["closed_peer",d.pins.parentPeer]])eq("API closed parent "+k,a.parent[k],v);
 eq("API current freeze",a.current_control.frozen,p.frozen);eq("API current interface",a.current_control.interface,p.interface);
 eq("API current manifest",a.current_control.manifest,p.manifest);eq("API current selection",a.current_control.selection,p.selection);
 eq("API current whole peer",a.current_control.whole_peer,p.current_control_review.review);
 eq("API complete source inverse",a.preservation.whole_source_inverse,d.pins.inverse);eq("API complete plan inverse",a.preservation.plan_inverse,d.pins.planInverse);
 eq("API ten code regions",a.preservation.exact_regions,10);eq("API twenty plan fields",a.preservation.plan_inverse_fields,20);
 eq("API no added qualification",a.preservation.no_new_provider_qualification,true);
 eq("API current941 scope",a.scope.current_consumption_context,p.current_consumption_context);
 eq("API exact scope totals",[a.scope.providers,a.scope.old38_omissions,a.scope.fully_emitted_additional_saved_objects,a.scope.selected_sources,a.scope.source_bytes,a.scope.full_public_types,a.scope.source_audits,a.scope.current_exclusions],[47,38,9,14,200404,82,65,941]);
 eq("API current source0",a.scope.source0,p.targets[0].source);eq("API unchanged13",a.scope.unchanged_remaining_sources,13);
 eq("API actual29 zero admission",a.scope.previous_original29_new_admissions,0);
 eq("API prior29 exact snapshot",a.added_reader.prior29_qualification,p.guard29_consumption_snapshot);
 eq("API no invented prior29 emitted records",a.added_reader.prior29_authority_documents_emitted,false);
 eq("API no prior29 reobservation",a.added_reader.prior29_observer_reexecution,0);
 eq("API fixture",a.synthetic.adapter,d.pins.fixture);eq("API synthetic results",a.synthetic.results,d.pins.results);
 eq("API four focused results",[a.synthetic.cases,a.synthetic.passed,a.synthetic.failed],[4,4,0]);
 eq("API author187",a.author_validation.static_comparisons,187);eq("API author zero findings",a.author_validation.static_findings,0);
 eq("saved author187",d.authorChecks.comparisons,187);eq("saved author findings",d.authorChecks.findings,[]);
 eq("author subject executions",Object.values(a.execution).every(x=>x===0),true);
 eq("INDEX API",ix.api,d.pins.api);eq("INDEX current source",ix.current_source,d.pins.source);eq("INDEX current plan",ix.current_plan,d.pins.plan);
 eq("HANDOFF INDEX",h.index,d.pins.index);eq("HANDOFF API",h.api,d.pins.api);eq("HANDOFF MAP",h.map,d.pins.map);
 eq("HANDOFF source",h.source,d.pins.source);eq("HANDOFF plan",h.plan,d.pins.plan);eq("HANDOFF inverse",h.whole_inverse,d.pins.inverse);
 eq("all15 author delivery paths",d.readback.rows.length,15);
 eq("unique author paths",new Set(d.readback.rows.map(r=>r.path)).size,15);
 for(const r of d.readback.rows){ck("complete text read "+r.path,r.whole_text_readback);eq("exact physical pin "+r.path,r.actual,r.expected);}
 ck("no native source or activation path",d.readback.rows.every(r=>!r.path.endsWith(".lean")&&!r.path.endsWith("/ACTIVATE.json")));
 return {schema:"P196_GUARD30_OBSERVER_FINAL_DELIVERY_JOIN_V1",comparisons:checks.length,checks,findings:checks.filter(x=>!x.ok),author_delivery_paths:15,observer_or_native_executions:0,original_endpoint_reads:0,synthetic_reexecutions:0};
}
