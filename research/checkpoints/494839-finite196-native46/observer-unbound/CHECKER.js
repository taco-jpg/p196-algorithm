/* Static verification only. Never invokes an observer or any actual route. */
function checkNative46UnboundObserver(I,H){
 const d=I.documents,checks=[],findings=[],eq=(n,a,b)=>check(n,H.equal(a,b));
 function check(name,ok){checks.push({name,pass:!!ok});if(!ok)findings.push({check:name});return !!ok;}
 for(const name of Object.keys(d).sort()){const w=d[name];check("whole wrapper "+name,w&&typeof w.raw==="string"&&!!w.pin);if(w&&typeof w.raw==="string")eq("whole identity "+name,H.textPin(w.raw),w.pin);}
 const parse=k=>JSON.parse(d[k].raw),p=parse("plan"),o=parse("prior_plan"),m=parse("manifest"),pool=parse("providers"),a=parse("adoption"),r=parse("ratification"),si=parse("source_inverse"),pi=parse("plan_inverse");
 eq("current source inverse pin",si.after,d.source.pin);eq("prior source inverse pin",si.before,d.prior_source.pin);
 let s=d.prior_source.raw;
 for(const [i,e]of si.edits.entries()){eq("source forward anchor "+i,s.slice(e.offset_utf16,e.offset_utf16+e.before.length),e.before);s=s.slice(0,e.offset_utf16)+e.after+s.slice(e.offset_utf16+e.before.length);}
 eq("complete source forward",s,d.source.raw);
 for(let i=si.edits.length-1;i>=0;i--){const e=si.edits[i];eq("source reverse anchor "+i,s.slice(e.offset_utf16,e.offset_utf16+e.after.length),e.after);s=s.slice(0,e.offset_utf16)+e.before+s.slice(e.offset_utf16+e.after.length);}
 eq("complete source reverse",s,d.prior_source.raw);
 const strip=x=>x.replace(/Native4[56](?![0-9])/g,"NativeCURRENT").replace(/NATIVE4[56](?![0-9])/g,"NATIVECURRENT").replace(/native4[56](?![0-9])/g,"nativecurrent").replace(/const EXPECTED_PLAN=\{[^\n]+\};/,"const EXPECTED_PLAN=EXACT_PIN;");
 eq("all source type object axiom and partial gates literal",strip(d.source.raw),strip(d.prior_source.raw));
 check("literal numeric runtime protocol",d.source.raw.includes('const suffix="/native311-runtime-"+run.id')&&!d.source.raw.includes("native461-runtime"));
 check("current function declared",d.source.raw.includes("async function observeFinite196Native46(planRaw,input,readMember)"));
 const actualPlan=JSON.parse(d.source.raw.match(/const EXPECTED_PLAN=(\{[^\n]+\});/)[1]);eq("source exact new plan",actualPlan,d.plan.pin);
 eq("prior plan pin",pi.before,d.prior_plan.pin);eq("current plan pin",pi.after,d.plan.pin);
 eq("prior exact JSON serialization",JSON.stringify(o,null,2)+"\n",d.prior_plan.raw);eq("current exact JSON serialization",JSON.stringify(p,null,2)+"\n",d.plan.raw);
 eq("prior plan order",Object.keys(o),pi.before_key_order);eq("current plan order",Object.keys(p),pi.after_key_order);
 let q=JSON.parse(JSON.stringify(o));
 for(const f of pi.fields){eq("plan original presence "+f.key,Object.hasOwn(q,f.key),f.before_present);if(f.before_present)eq("plan original field "+f.key,q[f.key],f.before);if(f.after_present)q[f.key]=f.after;else delete q[f.key];}
 q=Object.fromEntries(pi.after_key_order.map(k=>[k,q[k]]));eq("whole plan forward",JSON.stringify(q,null,2)+"\n",d.plan.raw);
 for(let i=pi.fields.length-1;i>=0;i--){const f=pi.fields[i];eq("plan current presence "+f.key,Object.hasOwn(q,f.key),f.after_present);if(f.after_present)eq("plan current field "+f.key,q[f.key],f.after);if(f.before_present)q[f.key]=f.before;else delete q[f.key];}
 q=Object.fromEntries(pi.before_key_order.map(k=>[k,q[k]]));eq("whole plan reverse",JSON.stringify(q,null,2)+"\n",d.prior_plan.raw);
 for(const k of pi.unchanged_fields)eq("literal retained plan field "+k,p[k],o[k]);
 eq("current schema",p.schema,"P196_FINITE196_NATIVE46_OBSERVER_PLAN_V1");
 eq("genuinely unbound status",p.status,"UNBOUND_PENDING_ACTUAL_NATIVE_ORIGIN_AND_ORIGINAL_CUSTODY");
 for(const path of p.unbound_fields){const v=path.split(".").reduce((x,k)=>x?.[k],p);eq("explicit pending "+path,v,null);}
 eq("no current execution",p.execution,{actual_observer_invocations:0,native_invocations:0,provider_invocations:0,old_original_endpoint_requests:0});
 eq("current frozen control identities",p.frozen,{controller:d.controller.pin,manifest:d.manifest.pin,workflow:d.workflow.pin,control_peer:null,release:null,activation:null});
 eq("exact frozen source order",p.targets,m.build_order);eq("exact counts",p.counts,m.counts);eq("exact limits",p.limits,m.limits);eq("whole baseline",p.baseline,m.baseline);
 eq("current consumption",p.excluded_source_count,1177);eq("whole current consumption count",parse("current").count,1177);
 eq("current workflow path",p.workflow_path,m.workflow_path);eq("current checkpoint root",p.checkpoint_root,m.checkpoint_root);
 check("source step in workflow",d.workflow.raw.includes("name: "+p.expected_run.source_step));
 eq("run context pending",p.expected_run,{id:null,head:null,stage:null,attempt:1,run_number:1,job_name:"preserve-original-bytes",source_step:"Copy225 exact existing objects and verify frozen fresh Lean sources",job_id:null});
 const verified={manifest:d.manifest.pin,baseline:m.baseline,verified:m.build_order.map(t=>({module:t.module,source:t.source,driver:t.public_type_audit.source,API:t.api,peer:t.peer})),counts:m.counts,excluded_source_count:1177,prior_qualification_scope_unchanged:true,old_source_type_provider_invocations:0,old_original_endpoint_requests:0};
 eq("exact complete INPUTS_VERIFIED shape",p.expected_inputs_verified,verified);
 eq("restored provider count",p.expected_restore.providers.length,225);
 for(let i=0;i<pool.providers.length;i++){const v=pool.providers[i];eq("whole provider restoration projection "+i,p.expected_restore.providers[i],{module:v.module,source:v.source,object:v.object,imports:v.imports,qualification:Object.fromEntries(["status","kind","qualification"].filter(k=>Object.hasOwn(v,k)).map(k=>[k,v[k]])),provider_compiler_invocations:0,prior_type_reexecutions:0});}
 eq("restored complete outer shape",Object.keys(p.expected_restore),["authority","providers","provider_count","object_bytes","provider_compiler_invocations","prior_type_reexecutions","old_original_endpoint_requests","old_archive_downloads"]);
 eq("restored authority",p.expected_restore.authority,m.baseline);eq("restored object bytes",p.expected_restore.object_bytes,128749088);
 eq("sum copied object bytes",pool.providers.reduce((n,v)=>n+v.object.bytes,0),128749088);
 for(const k of ["provider_compiler_invocations","prior_type_reexecutions","old_original_endpoint_requests","old_archive_downloads"])eq("restore zero "+k,p.expected_restore[k],0);
 eq("runtime whole literal",p.expected_runtime,o.expected_runtime);eq("allowed axioms literal",p.allowed_axioms,o.allowed_axioms);eq("official modules",p.official_sdk_modules,m.official_sdk_modules);
 for(const [i,t]of p.targets.entries()){eq("target index "+i,t.index,i);eq("target driver audit names "+i,t.public_type_audit.audits,t.audits);eq("target source pin "+i,t.source,m.build_order[i].source);eq("target complete driver pin "+i,t.public_type_audit.source,m.build_order[i].public_type_audit.source);}
 eq("selected sources",p.targets.length,9);eq("selected full types",p.targets.reduce((n,t)=>n+t.public_type_audit.public_type_count,0),29);eq("selected audits",p.targets.reduce((n,t)=>n+t.audits.length,0),29);
 eq("source byte sum",p.targets.reduce((n,t)=>n+t.source.bytes,0),86704);eq("driver byte sum",p.targets.reduce((n,t)=>n+t.public_type_audit.source.bytes,0),17299);
 eq("Root actual providers",r.providers,d.providers.pin);eq("Root actual current",r.current,d.current.pin);eq("Root actual adoption",r.adoption,d.adoption.pin);
 const pa=p.prior_actual_authority,oa=o.prior_actual_authority;
 eq("current prior adoption",pa.adoption,d.adoption.pin);eq("current prior observer",pa.observer,a.observer);eq("current prior observation",pa.observation,a.observer_result);eq("current prior ratification",pa.ratification,d.ratification.pin);
 eq("current225 explicit authority",pa.native45_actual_authority,{providers:d.providers.pin,current:d.current.pin,adoption:d.adoption.pin,ratification:d.ratification.pin,provider_count:225,consumed_source_count:1177,total_object_bytes:128749088});
 for(const [k,v]of Object.entries(oa))if(Object.hasOwn(pa.prior_native43_current_partition_history,k))eq("previous current43 partition retained "+k,pa.prior_native43_current_partition_history[k],v);else eq("whole inherited authority field "+k,pa[k],v);
 for(const k of ["comparisons","findings","actual_observer_invocations","complete_results","valid_results","original_job_log_requests","source_and_type_admissions","consumed","rejected_sources","uninvoked","unresolved_sources","no_source_entry","held_source_objects","source_rejected_only"])if(Object.hasOwn(a,k))eq("closed actual45 partition "+k,pa[k],a[k]);
 eq("actual45 observer execution",pa.native45_observer_execution,a.observer_execution);
 eq("actual45 whole Root ratification",pa.native45_ratification,r);
 eq("actual45 zero44 history retained",pa.native44_zero_entry_history,a.prior_native44_zero_entry_history);
 eq("actual45 original transport retained",pa.native45_transport_history,a.current_native45_transport_history);
 eq("actual45 original consumer retained",pa.native45_activation_consumer_history,a.current_native45_activation_consumer);
 for(const [dest,src]of Object.entries({historical_native45_current_evidence:"current_original_evidence",historical_native45_publication_history:"current_publication_history",historical_native45_complete_validation_preflight:"complete_validation_preflight",historical_native45_transport_preflight:"transport_preflight",historical_native45_syntax_preflight:"syntax_only_preflight",historical_native45_activation_consumer_preflight:"activation_consumer_preflight",historical_native45_concurrent_union_policy:"concurrent_held_union_policy",historical_native45_origin_binding:"current_origin_binding",historical_native45_prepared_control_review:"prepared_control_review",historical_native45_stage_readback:"root_stage_readback",historical_native45_frozen_manifest_identity:"frozen_manifest_identity"}))eq("complete historical45 "+src,p[dest],o[src]);
 eq("data gate exact checker",p.complete_validation_preflight.checker,d.gate_checker.pin);eq("data gate exact input",p.complete_validation_preflight.input,d.gate_input.pin);eq("data gate exact workflow",p.complete_validation_preflight.workflow,d.gate_workflow.pin);eq("data gate exact interface",p.complete_validation_preflight.interface,d.gate_interface.pin);
 eq("truthful data gate compile scope",p.complete_validation_preflight.complete_controller_compile_by_this_data_gate,false);
 eq("current source/runtime compile in native bootstrap",p.syntax_only_preflight.enforced_by_current_workflow,d.workflow.pin);
 eq("current exact peer token",p.activation_consumer_preflight.required_peer_status,"CLOSED_COMPACT_FINITE196_NATIVE46_CONTROL");
 eq("native46 input schema",p.input_contract.schema,"P196_FINITE196_NATIVE46_OBSERVER_INPUT_V1");
 eq("same exact six-document roles",p.input_contract.documents,["run","jobs","result","inventory","activation","custody"]);
 eq("current direct custody schema",p.input_contract.custody_schema,"P196_ROOT_NATIVE46_ORIGINAL_CUSTODY_V1");
 eq("current direct custody required fields",p.input_contract.custody_required,o.input_contract.custody_required);
 return {schema:"P196_NATIVE46_UNBOUND_OBSERVER_STATIC_V1",status:findings.length?"FINDINGS":"CLOSED_UNBOUND_OBSERVER_PREPARATION_NO_ACTUAL_ENTRY",comparisons:checks.length,checks,findings,source:d.source.pin,plan:d.plan.pin,source_inverse:d.source_inverse.pin,plan_inverse:d.plan_inverse.pin,document_count:Object.keys(d).length,whole_document_bytes:Object.values(d).reduce((n,w)=>n+w.pin.bytes,0),actual_observer_invocations:0,native_invocations:0,original_endpoint_requests:0};
}
