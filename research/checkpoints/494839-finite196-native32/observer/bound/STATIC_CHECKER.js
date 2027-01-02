/* Pure current-origin metadata and exact-text checks; never invokes an observer. */
function checkNative32ObserverBinding(d,H){
 const checks=[],findings=[];const test=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)findings.push({check:name});};const eq=(name,a,b)=>test(name,H.equal(a,b));
 for(const[k,w]of Object.entries(d)){if(w&&w.pin&&typeof w.raw==="string"){eq("whole immutable binding wrapper "+k,H.textPin(w.raw),w.pin);if(w.data!==undefined)eq("whole JSON wrapper "+k,JSON.parse(w.raw),w.data);}}
 const p=d.plan.data,u=d.unbound_plan.data,o=d.origin,r=d.activation_receipt.data,e=d.publisher_entry.data;
 eq("bound plan status",p.status,"FROZEN_CURRENT_NATIVE32_ORIGINAL_IDENTITIES_COMPLETE_TERMINAL_EVIDENCE_PENDING");
 eq("no unassigned origin",p.unbound_fields,[]);
 eq("complete frozen controller",p.frozen.controller,d.manifest.data.build_order?u.frozen.controller:null);
 eq("complete frozen manifest",p.frozen.manifest,d.manifest.pin);eq("current control peer",p.frozen.control_peer,d.control_peer.pin);eq("current release",p.frozen.release,d.release.pin);eq("actual activation pin",p.frozen.activation,d.activation.pin);
 eq("whole actual activation object",p.original_activation,d.activation.data);
 for(const[k,v]of Object.entries(o))eq("Root actual origin "+k,p.expected_run[k],v);
 eq("actual stage readback",p.root_stage_readback,d.stage_readback.pin);
 eq("Root distinct peer status",d.control_peer.data.status,"CLOSED_COMPACT_FINITE196_NATIVE32_CONTROL");eq("Root distinct findings",d.control_peer.data.findings,[]);
 eq("complete Root counts",d.control_peer.data.counts,p.counts);eq("flat release counts",d.release.data.counts,p.counts);
 for(const k of ["controller","manifest","workflow"]){eq("Root control identity "+k,d.control_peer.data.subject[k],p.frozen[k]);eq("flat release identity "+k,d.release.data[k],p.frozen[k]);eq("activation identity "+k,d.activation.data[k],p.frozen[k]);}
 eq("flat release status",d.release.data.status,"ROOT_RELEASED_FIXED_FRESH_SOURCE_NATIVE_BATCH");
 eq("actual publication receipt schema",r.schema,"P196_NATIVE32_ACTUAL_PUBLISHER_RECEIPT_V1");
 eq("exact immutable publisher",e.publisher,d.publisher.pin);eq("release publisher",d.release.data.publisher,d.publisher.pin);
 eq("one publisher call",r.publisher_invocations,1);eq("successful original activation",r.successful,true);eq("no automatic retry",e.automatic_retry_allowed,false);
 eq("successful parent",r.result.parent,o.stage);eq("successful head",r.result.commit,o.head);eq("successful activation",r.result.activation,d.activation.pin);eq("successful original ref publication",r.result.ref.success,true);eq("all six current-parent checks completed",r.result.checks,6);
 eq("actual publisher entry pin",r.entry,d.publisher_entry.pin);
 eq("actual publisher entry schema",e.schema,"P196_NATIVE32_ACTUAL_PUBLISHER_ENTRY_V1");eq("actual entry entered once",e.status,"ENTERED_ONCE");
 eq("actual entry peer",e.peer,d.control_peer.pin);eq("actual entry release",e.release,d.release.pin);
 eq("actual entry and receipt checkpoint",e.stage,r.stage_checkpoint);
 eq("actual entry current authority",e.current_authority,{providers:p.baseline.actual189,current:p.baseline.current1119,adoption:p.baseline.native31_adoption,ratification:p.baseline.native31_ratification});
 eq("actual receipt parent alias",r.actual_parent,r.result.parent);eq("actual receipt commit alias",r.actual_commit,r.result.commit);eq("actual receipt activation alias",r.activation,r.result.activation);
 test("positive exact registered run",Number.isSafeInteger(o.id)&&o.id>0);test("positive exact registered job",Number.isSafeInteger(o.job_id)&&o.job_id>0);
 eq("canonical readback status",d.stage_readback.data.status,"ALL_PATHS_MATCH");eq("initial checkpoint readback commit",d.stage_readback.data.commit,r.stage_checkpoint.commit);eq("canonical readback mismatches",d.stage_readback.data.mismatches,0);
 for(const key of ["tree","parent","paths"])eq("initial checkpoint "+key,d.stage_readback.data[key],r.stage_checkpoint[key]);
 const needed=[[p.checkpoint_root+"/CONTROLLER.py",p.frozen.controller],[p.checkpoint_root+"/MANIFEST.json",p.frozen.manifest],[p.checkpoint_root+"/PEER.json",p.frozen.control_peer],[p.checkpoint_root+"/ROOT_RELEASE.json",p.frozen.release],[p.workflow_path,p.frozen.workflow]];
 for(const[path,pin]of needed)test("physical canonical control "+path,d.stage_readback.data.checks.some(c=>c.path===path&&c.sha===pin.git_blob&&c.matched===true));
 eq("initial checkpoint readback pin",e.readback,d.stage_readback.pin);
 eq("publication history one call",p.current_publication_history.publisher_invocations,1);eq("publication history one activation",p.current_publication_history.actual_native_activations,1);
 eq("publication history exact receipt",p.current_publication_history.activation_receipt,d.activation_receipt.pin);
 eq("publication history embedded result selector",p.current_publication_history.publication_result,{record:d.activation_receipt.pin,path:["result"]});
 eq("publication history initial checkpoint",p.current_publication_history.initial_stage_checkpoint,r.stage_checkpoint.commit);
 eq("publication history later actual parent",p.current_publication_history.actual_activation_parent,o.stage);
 eq("publication history actual head",p.current_publication_history.actual_activation_head,o.head);
 eq("publication history all current-parent checks",p.current_publication_history.successful_publisher_checks,6);
 const basis=p.current_publication_history.parent_preflight_basis;
 eq("parent preflight exact reviewed publisher",basis.publisher,d.publisher.pin);
 eq("parent preflight immutable result selector",basis.returned_result,{record:d.activation_receipt.pin,path:["result"]});
 eq("parent preflight absent activation required",basis.activation_absent_required,true);
 eq("parent preflight five exact files",basis.required_files.length,5);
 eq("complete six actual parent checks",r.parent_checks,[...basis.required_files,{activation_absent:true}]);
 eq("publication history publisher entry",p.current_publication_history.publisher_entry,d.publisher_entry.pin);
 eq("publication history actual raw schema",p.current_publication_history.actual_receipt_schema,r.schema);
 for(const[path,pin]of needed)eq("parent preflight exact file "+path,basis.required_files.filter(c=>c.path===path&&H.equal(c.pin,pin)).length,1);
 for(const token of ['const checks=reads.map(r=>{if(r.status!=="fulfilled")throw r.reason;return r.value;});','checks:checks.length','return{activation_absent:true};','throw Error("native32 actual-parent mismatch "+name)','force:false'])test("exact reviewed publisher guard "+token,d.publisher.raw.includes(token));
 test("current single-call history invents no failed call",!Object.prototype.hasOwnProperty.call(p.current_publication_history,"first_publisher_preentry_failure")&&!Object.prototype.hasOwnProperty.call(p.current_publication_history,"second_publisher_result"));
 eq("prior31 publication history literal",p.prior_actual_authority.native31_publication_history,u.prior_actual_authority.native31_publication_history);
 const mutable=new Set(["status","frozen","original_activation","expected_run","unbound_fields","root_stage_readback","qualification","current_publication_history"]);
 for(const k of Object.keys(u).filter(k=>!mutable.has(k)))eq("literal complete preparatory scope "+k,p[k],u[k]);
 eq("exact unchanged compiler source step",p.expected_run.source_step,u.expected_run.source_step);
 eq("first run/attempt",{attempt:p.expected_run.attempt,run_number:p.expected_run.run_number},{attempt:1,run_number:1});
 eq("189 complete provider projections",p.expected_restore.providers,u.expected_restore.providers);
 eq("six complete source/type/API/peer tuples",p.targets,u.targets);
 eq("15 complete types and audits",{types:p.counts.public_types,audits:p.counts.ordered_audits},{types:15,audits:15});
 eq("historical Native24 evaluations2/2/1",p.prior_actual_authority.native24_data_adopter_history,u.prior_actual_authority.native24_data_adopter_history);
 eq("separate Native25 zero-entry history",p.prior_actual_authority.native25_zero_entry_history,u.prior_actual_authority.native25_zero_entry_history);
 eq("all previous histories literal",p.prior_actual_authority,u.prior_actual_authority);
 eq("zero observer invocations",p.execution.actual_observer_invocations,0);
 const rebuilt=Function(d.plan_binder.raw+";return bindNative32ObserverPlan;")()(d,H);eq("deterministic whole origin binding",rebuilt,p);
 function inverse(w,before,after,label){const z=w.data;eq(label+" complete before",z.before_utf8,before.raw);eq(label+" complete after",z.after_utf8,after.raw);eq(label+" before pin",z.before,before.pin);eq(label+" after pin",z.after,after.pin);
 let f=before.raw;for(const e of z.ordered_edits){test(label+" exact forward slice "+e.at_utf16,f.slice(e.at_utf16,e.at_utf16+e.before.length)===e.before);f=f.slice(0,e.at_utf16)+e.after+f.slice(e.at_utf16+e.before.length);}eq(label+" whole forward",f,after.raw);
 let b=after.raw;for(const e of [...z.ordered_edits].reverse()){test(label+" exact reverse slice "+e.at_utf16,b.slice(e.at_utf16,e.at_utf16+e.after.length)===e.after);b=b.slice(0,e.at_utf16)+e.before+b.slice(e.at_utf16+e.after.length);}eq(label+" whole reverse",b,before.raw);}
 inverse(d.source_inverse,d.prior_observer,d.source,"complete Native31 source");
 inverse(d.plan_inverse,d.prior_plan,d.plan,"complete Native31 plan");
 inverse(d.binding_source_inverse,d.unbound_source,d.source,"preparatory source binding");
 inverse(d.binding_plan_inverse,d.unbound_plan,d.plan,"preparatory plan binding");
 inverse(d.schema_inverse,d.unbound_schema,d.schema,"schema binding");
 const line=pin=>"const EXPECTED_PLAN="+JSON.stringify(pin)+";";
 eq("source binding changes only exact plan pin",d.source.raw,d.unbound_source.raw.replace(line(d.unbound_plan.pin),line(d.plan.pin)));
 eq("entire current observer has literal original gates",d.source.raw,d.prior_observer.raw.replace(line(d.prior_plan.pin),line(d.plan.pin)).replaceAll("Native31","Native32").replaceAll("NATIVE31","NATIVE32").replaceAll("native31","native32"));
 eq("current schema subject",d.schema.data.subject,{source:d.source.pin,plan:d.plan.pin});eq("current schema origin",d.schema.data.actual_origin,p.expected_run);eq("current schema still requires same evidence",d.schema.data.input,d.unbound_schema.data.input);eq("current schema still requires same member bytes",d.schema.data.readMember,d.unbound_schema.data.readMember);eq("current outcome contract literal",d.schema.data.output,d.unbound_schema.data.output);
 eq("retained preparatory checks close",d.preparation_checks.data.status,"CLOSED_PREPARATORY_OBSERVER_STATIC");eq("retained preparatory checks findings",d.preparation_checks.data.findings,[]);eq("retained preparatory source",d.preparation_checks.data.subject.source,d.unbound_source.pin);eq("retained preparatory plan",d.preparation_checks.data.subject.plan,d.unbound_plan.pin);
 try{new Function(d.source.raw);test("syntax only; observer entry uninvoked",true);}catch(e){test("syntax only; observer entry uninvoked",false);}
 return{schema:"P196_FINITE196_NATIVE32_OBSERVER_BOUND_STATIC_CHECKS_V1",status:findings.length?"OPEN_FINDINGS":"CLOSED_CURRENT_BYTE_OBSERVER_STATIC_BINDING",subject:{source:d.source.pin,plan:d.plan.pin,schema:d.schema.pin},comparisons:checks.length,findings,checks,retained_preparation:{checks:d.preparation_checks.pin,comparisons:d.preparation_checks.data.comparisons,findings:0},execution:{actual_observer_invocations:0,compiler_invocations:0,provider_invocations:0,actual_adopter_invocations:0,original_endpoint_requests:0,ref_actions:0}};
}
