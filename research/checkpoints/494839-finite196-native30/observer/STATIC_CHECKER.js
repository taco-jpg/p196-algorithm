/* Pure current-origin metadata and exact-text checks; never invokes an observer. */
function checkNative30ObserverBinding(d,H){
 const checks=[],findings=[];const test=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)findings.push({check:name});};const eq=(name,a,b)=>test(name,H.equal(a,b));
 for(const[k,w]of Object.entries(d)){if(w&&w.pin&&typeof w.raw==="string"){eq("whole immutable binding wrapper "+k,H.textPin(w.raw),w.pin);if(w.data!==undefined)eq("whole JSON wrapper "+k,JSON.parse(w.raw),w.data);}}
 const p=d.plan.data,u=d.unbound_plan.data,o=d.origin,r=d.activation_receipt.data;
 eq("bound plan status",p.status,"FROZEN_CURRENT_NATIVE30_ORIGINAL_IDENTITIES_COMPLETE_TERMINAL_EVIDENCE_PENDING");
 eq("no unassigned origin",p.unbound_fields,[]);
 eq("complete frozen controller",p.frozen.controller,d.manifest.data.build_order?u.frozen.controller:null);
 eq("complete frozen manifest",p.frozen.manifest,d.manifest.pin);eq("current control peer",p.frozen.control_peer,d.control_peer.pin);eq("current release",p.frozen.release,d.release.pin);eq("actual activation pin",p.frozen.activation,d.activation.pin);
 eq("whole actual activation object",p.original_activation,d.activation.data);
 for(const[k,v]of Object.entries(o))eq("Root actual origin "+k,p.expected_run[k],v);
 eq("actual stage readback",p.root_stage_readback,d.stage_readback.pin);
 eq("Root distinct peer status",d.control_peer.data.status,"CLOSED_COMPACT_FINITE196_NATIVE30_CONTROL");eq("Root distinct findings",d.control_peer.data.findings,[]);
 eq("complete Root counts",d.control_peer.data.counts,p.counts);eq("flat release counts",d.release.data.counts,p.counts);
 for(const k of ["controller","manifest","workflow"]){eq("Root control identity "+k,d.control_peer.data.subject[k],p.frozen[k]);eq("flat release identity "+k,d.release.data[k],p.frozen[k]);eq("activation identity "+k,d.activation.data[k],p.frozen[k]);eq("receipt identity "+k,r.controls[k],p.frozen[k]);}
 eq("current receipt run",r.origin.run_id,o.id);eq("current receipt job",r.origin.job_id,o.job_id);eq("current receipt head",r.origin.head,o.head);eq("current receipt stage",r.origin.stage,o.stage);
 eq("publisher calls are two",r.publisher_invocations,2);eq("one actual native activation",r.actual_native_activations,1);
 eq("first read-only failure",r.first_publisher_preentry_failure,d.publication_failure.pin);eq("second success record",r.second_publisher_result,d.publication_success.pin);
 for(const k of ["activation_blob_created","tree_created","commit_created","ref_action"])eq("first call created no "+k,d.publication_failure.data[k],false);
 eq("first call zero native activations",d.publication_failure.data.actual_native_activations,0);
 eq("first failure status",d.publication_failure.data.status,"READ_ONLY_CONTENT_FETCH_FAILED_BEFORE_ACTIVATION_CREATION");
 eq("first failed read index",d.publication_failure.data.failed_read_index,0);
 eq("required uppercase placement preserved",d.publication_failure.data.failed_path,p.checkpoint_root+"/CONTROLLER.py");
 eq("first failure publisher exact",d.publication_failure.data.publisher,d.publisher.pin);
 eq("successful parent",d.publication_success.data.parent,o.stage);eq("successful head",d.publication_success.data.commit,o.head);eq("successful activation",d.publication_success.data.activation,d.activation.pin);eq("successful original ref publication",d.publication_success.data.ref.success,true);
 eq("canonical readback status",d.stage_readback.data.status,"ALL_PATHS_MATCH");eq("initial checkpoint readback commit",d.stage_readback.data.commit,r.stage_checkpoint);eq("canonical readback mismatches",d.stage_readback.data.mismatches,0);
 const needed=[[p.checkpoint_root+"/CONTROLLER.py",p.frozen.controller],[p.checkpoint_root+"/MANIFEST.json",p.frozen.manifest],[p.checkpoint_root+"/PEER.json",p.frozen.control_peer],[p.checkpoint_root+"/ROOT_RELEASE.json",p.frozen.release],[p.workflow_path,p.frozen.workflow]];
 for(const[path,pin]of needed)test("physical canonical control "+path,d.stage_readback.data.checks.some(c=>c.path===path&&c.sha===pin.git_blob&&c.matched===true));
 eq("exact registered activation receipt",r.status,"ONE_ORIGINAL_NATIVE_ACTIVATION_REGISTERED");
 eq("exact immutable publisher",r.publisher,d.publisher.pin);eq("receipt publisher controls",r.controls.publisher,d.publisher.pin);
 eq("initial checkpoint pin",r.stage_readback,d.stage_readback.pin);
 eq("complete actual parent checks",r.actual_parent_checks.length,6);
 eq("single absent-activation check",r.actual_parent_checks.filter(x=>x.activation_absent===true).length,1);
 eq("complete first parent independent readback",d.publication_failure.data.independent_same_parent_readback.length,5);
 for(const[path,pin]of needed){
  eq("exact actual-parent immutable file "+path,r.actual_parent_checks.filter(c=>c.path===path&&H.equal(c.pin,pin)).length,1);
  eq("exact first-parent independent whole-file readback "+path,d.publication_failure.data.independent_same_parent_readback.filter(c=>c.path===path&&H.equal(c.pin,pin)&&c.matched===true).length,1);
 }
 eq("publication history keeps initial checkpoint",p.current_publication_history.initial_stage_checkpoint,r.stage_checkpoint);
 eq("publication history keeps first actual parent",p.current_publication_history.first_failure_actual_parent,d.publication_failure.data.actual_parent);
 eq("publication history keeps later actual parent",p.current_publication_history.actual_activation_parent,o.stage);
 eq("publication history preserves whole actual-parent checks",p.current_publication_history.actual_parent_checks,r.actual_parent_checks);
 eq("publication history keeps both invocation records",[p.current_publication_history.first_publisher_preentry_failure,p.current_publication_history.second_publisher_result],[d.publication_failure.pin,d.publication_success.pin]);
 eq("prior29 publication history literal",p.prior_actual_authority.native29_publication_history,u.prior_actual_authority.native29_publication_history);
 const mutable=new Set(["status","frozen","original_activation","expected_run","unbound_fields","root_stage_readback","qualification","current_publication_history"]);
 for(const k of Object.keys(u).filter(k=>!mutable.has(k)))eq("literal complete preparatory scope "+k,p[k],u[k]);
 eq("exact unchanged six-word compiler source step",p.expected_run.source_step,u.expected_run.source_step);
 eq("first run/attempt",{attempt:p.expected_run.attempt,run_number:p.expected_run.run_number},{attempt:1,run_number:1});
 eq("180 complete provider projections",p.expected_restore.providers,u.expected_restore.providers);
 eq("six complete source/type/API/peer tuples",p.targets,u.targets);
 eq("14 types and audits",{types:p.counts.public_types,audits:p.counts.ordered_audits},{types:14,audits:14});
 eq("historical Native24 evaluations2/2/1",p.prior_actual_authority.native24_data_adopter_history,u.prior_actual_authority.native24_data_adopter_history);
 eq("separate Native25 zero-entry history",p.prior_actual_authority.native25_zero_entry_history,u.prior_actual_authority.native25_zero_entry_history);
 eq("all previous histories literal",p.prior_actual_authority,u.prior_actual_authority);
 eq("zero observer invocations",p.execution.actual_observer_invocations,0);
 const rebuilt=Function(d.plan_binder.raw+";return bindNative30ObserverPlan;")()(d,H);eq("deterministic whole origin binding",rebuilt,p);
 function inverse(w,before,after,label){const z=w.data;eq(label+" complete before",z.before_utf8,before.raw);eq(label+" complete after",z.after_utf8,after.raw);eq(label+" before pin",z.before,before.pin);eq(label+" after pin",z.after,after.pin);
 let f=before.raw;for(const e of z.ordered_edits){test(label+" exact forward slice "+e.at_utf16,f.slice(e.at_utf16,e.at_utf16+e.before.length)===e.before);f=f.slice(0,e.at_utf16)+e.after+f.slice(e.at_utf16+e.before.length);}eq(label+" whole forward",f,after.raw);
 let b=after.raw;for(const e of [...z.ordered_edits].reverse()){test(label+" exact reverse slice "+e.at_utf16,b.slice(e.at_utf16,e.at_utf16+e.after.length)===e.after);b=b.slice(0,e.at_utf16)+e.before+b.slice(e.at_utf16+e.after.length);}eq(label+" whole reverse",b,before.raw);}
 inverse(d.source_inverse,d.prior_observer,d.source,"complete Native29 source");
 inverse(d.plan_inverse,d.prior_plan,d.plan,"complete Native29 plan");
 inverse(d.binding_source_inverse,d.unbound_source,d.source,"preparatory source binding");
 inverse(d.binding_plan_inverse,d.unbound_plan,d.plan,"preparatory plan binding");
 inverse(d.schema_inverse,d.unbound_schema,d.schema,"schema binding");
 const line=pin=>"const EXPECTED_PLAN="+JSON.stringify(pin)+";";
 eq("source binding changes only exact plan pin",d.source.raw,d.unbound_source.raw.replace(line(d.unbound_plan.pin),line(d.plan.pin)));
 eq("entire current observer has literal original gates",d.source.raw,d.prior_observer.raw.replace(line(d.prior_plan.pin),line(d.plan.pin)).replaceAll("Native29","Native30").replaceAll("NATIVE29","NATIVE30").replaceAll("native29","native30"));
 eq("current schema subject",d.schema.data.subject,{source:d.source.pin,plan:d.plan.pin});eq("current schema origin",d.schema.data.actual_origin,p.expected_run);eq("current schema still requires same evidence",d.schema.data.input,d.unbound_schema.data.input);eq("current schema still requires same member bytes",d.schema.data.readMember,d.unbound_schema.data.readMember);eq("current outcome contract literal",d.schema.data.output,d.unbound_schema.data.output);
 eq("retained preparatory checks close",d.preparation_checks.data.status,"CLOSED_PREPARATORY_OBSERVER_STATIC");eq("retained preparatory checks findings",d.preparation_checks.data.findings,[]);eq("retained preparatory source",d.preparation_checks.data.subject.source,d.unbound_source.pin);eq("retained preparatory plan",d.preparation_checks.data.subject.plan,d.unbound_plan.pin);
 try{new Function(d.source.raw);test("syntax only; observer entry uninvoked",true);}catch(e){test("syntax only; observer entry uninvoked",false);}
 return{schema:"P196_FINITE196_NATIVE30_OBSERVER_BOUND_STATIC_CHECKS_V1",status:findings.length?"OPEN_FINDINGS":"CLOSED_CURRENT_BYTE_OBSERVER_STATIC_BINDING",subject:{source:d.source.pin,plan:d.plan.pin,schema:d.schema.pin},comparisons:checks.length,findings,checks,retained_preparation:{checks:d.preparation_checks.pin,comparisons:d.preparation_checks.data.comparisons,findings:0},execution:{actual_observer_invocations:0,compiler_invocations:0,provider_invocations:0,actual_adopter_invocations:0,original_endpoint_requests:0,ref_actions:0}};
}
