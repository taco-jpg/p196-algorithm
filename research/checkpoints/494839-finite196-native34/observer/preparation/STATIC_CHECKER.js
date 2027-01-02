/* Static metadata and complete-text comparison only. No actual observer entry is called. */
function checkNative34ObserverPreparation(d,H){
 const checks=[],findings=[];const test=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)findings.push({check:name});};const eq=(name,a,b)=>test(name,H.equal(a,b));
 const p=d.plan.data,m=d.manifest.data,old=d.prior_plan.data;
 for(const[k,w]of Object.entries(d)){if(w&&typeof w.raw==="string"&&w.pin){eq("whole immutable wrapper "+k,H.textPin(w.raw),w.pin);if(w.data!==undefined)eq("whole JSON "+k,JSON.parse(w.raw),w.data);}}
 eq("current namespace",p.schema,"P196_FINITE196_NATIVE34_OBSERVER_PLAN_V1");
 eq("preparation remains unentered",p.status,"PREPARATORY_EXACT_CONTROLS_ACTUAL_ORIGIN_UNASSIGNED");
 eq("manifest counts",p.counts,m.counts);eq("fixed counts",p.counts,{copied_providers:192,copied_object_bytes:103566304,new_sources:5,source_bytes:74469,drivers:5,driver_bytes:9305,public_types:14,ordered_audits:14});
 eq("complete target manifest",p.targets,m.build_order);eq("complete baseline",p.baseline,m.baseline);eq("complete current exclusions",p.excluded_source_count,1125);
 eq("frozen controller",p.frozen.controller,d.controller.pin);eq("frozen manifest",p.frozen.manifest,d.manifest.pin);eq("frozen workflow",p.frozen.workflow,d.workflow.pin);
 for(const path of p.unbound_fields){let v=p;for(const k of path.split("."))v=v?.[k];eq("explicit unassigned origin "+path,v,null);}
 eq("all origin placeholders listed",p.unbound_fields,["frozen.control_peer","frozen.release","frozen.activation","original_activation.stage_commit","original_activation.peer","original_activation.release","expected_run.id","expected_run.head","expected_run.stage","expected_run.job_id","root_stage_readback","current_publication_history"]);
 eq("unentered source scope",p.execution,{actual_observer_invocations:0,native_invocations:0,provider_invocations:0,old_original_endpoint_requests:0});
 eq("selected target count",p.targets.length,5);
 eq("complete public types",p.targets.reduce((n,t)=>n+t.public_type_audit.public_type_count,0),14);
 eq("complete ordered audits",p.targets.reduce((n,t)=>n+t.audits.length,0),14);
 eq("full source byte total",p.targets.reduce((n,t)=>n+t.source.bytes,0),74469);
 eq("full driver byte total",p.targets.reduce((n,t)=>n+t.public_type_audit.source.bytes,0),9305);
 eq("all current structures zero",p.targets.map(t=>t.public_type_audit.structure_field_count),Array(5).fill(0));
 const ready=new Set(d.actual192.data.providers.map(r=>r.module));
 for(const[tIndex,t]of p.targets.entries()){
  eq("frozen target index "+tIndex,t.index,tIndex);eq("source/type/API/peer identity "+tIndex,p.expected_inputs_verified.verified[tIndex],{module:t.module,source:t.source,driver:t.public_type_audit.source,API:t.api,peer:t.peer});
  test("topological qualified imports "+tIndex,t.imports.every(i=>p.official_sdk_modules.includes(i)||ready.has(i)));test("fresh own module "+tIndex,!ready.has(t.module));ready.add(t.module);
 }
 eq("first189 copied scope literal",p.expected_restore.providers.slice(0,189),old.expected_restore.providers);
 eq("restore count",p.expected_restore.providers.length,192);eq("restore bytes",p.expected_restore.providers.reduce((n,t)=>n+t.object.bytes,0),103566304);eq("restore authority",p.expected_restore.authority,m.baseline);
 for(const [i,r]of d.actual192.data.providers.entries())eq("whole current provider projection "+i,p.expected_restore.providers[i],{module:r.module,source:r.source,object:r.object,imports:r.imports,qualification:Object.fromEntries(["status","kind","qualification"].filter(k=>k in r).map(k=>[k,r[k]])),provider_compiler_invocations:0,prior_type_reexecutions:0});
 for(const k of ["provider_compiler_invocations","prior_type_reexecutions","old_original_endpoint_requests","old_archive_downloads"])eq("restore no reexecution "+k,p.expected_restore[k],0);
 for(const k of ["limits","expected_runtime","allowed_axioms","original_hash_utf8_helpers","historical_native11_pre_entry","held_base_safety_actual_authority"])eq("unchanged complete gate "+k,p[k],old[k]);
 eq("official SDK modules",p.official_sdk_modules,m.official_sdk_modules);
 eq("original document shape unchanged",p.input_contract.document_shape,old.input_contract.document_shape);eq("six whole original documents",p.input_contract.documents,old.input_contract.documents);eq("original custody required fields",p.input_contract.custody_required,old.input_contract.custody_required);eq("current-member callback contract",p.input_contract.readMember,old.input_contract.readMember);
 eq("first attempt",p.expected_run.attempt,1);eq("first run",p.expected_run.run_number,1);test("exact source step in frozen workflow",d.workflow.raw.includes("- name: "+p.expected_run.source_step+"\n"));
 const h=p.prior_actual_authority,a=d.adoption32.data,r=d.ratification32.data;
 eq("prior actual adoption",h.adoption,d.adoption32.pin);eq("prior actual ratification",h.ratification,d.ratification32.pin);eq("prior actual observer",h.observer,d.prior_observer.pin);eq("prior actual plan",h.observer_plan,d.prior_plan.pin);eq("prior actual observation",h.observation,d.observation32.pin);
 eq("actual previous comparison count",h.comparisons,909);eq("actual previous findings",h.findings,0);eq("actual previous admissions",h.source_and_type_admissions,a.source_and_type_admissions.length);eq("actual previous consumed",h.consumed,a.consumed.length);
 for(const k of ["rejected_sources","uninvoked","unresolved_sources","no_source_entry"])eq("exact actual previous partition "+k,h[k],a[k]);
 for(const k of Object.keys(old.prior_actual_authority).filter(k=>k.startsWith("prior_")||k.startsWith("native")))eq("retained earlier complete history "+k,h[k],old.prior_actual_authority[k]);
 eq("prior31 execution retained",{actual_observer_invocations:old.prior_actual_authority.actual_observer_invocations,complete_results:old.prior_actual_authority.complete_results,original_job_log_requests:old.prior_actual_authority.original_job_log_requests},h.prior_native31_observer_execution);
 eq("prior31 ratification retained",h.prior_native31_ratification,old.prior_actual_authority.ratification);
 eq("actual32 execution",{observer:h.actual_observer_invocations,complete:h.complete_results,log:h.original_job_log_requests},{observer:r.execution.actual_observer_invocations,complete:r.execution.complete_observer_results,log:r.execution.original_log_requests});
 eq("actual32 data receipt",h.native32_data_adopter_history.receipt,d.adopter_receipt32.pin);eq("actual32 observer receipt",h.native32_actual_observer_receipt,d.observer_receipt32.pin);
 eq("complete actual32 publication history",h.native32_publication_history,r.current_publication_history);
 eq("actual32 publication history is exactly one call",h.native32_publication_history.publisher_invocations,1);
 eq("exact current control publication still unassigned",p.current_publication_history,null);
 eq("schema source and plan",d.schema.data.subject,{source:d.source.pin,plan:d.plan.pin});
 eq("schema exact unbound fields",d.schema.data.pending_actual_fields,p.unbound_fields);
 function inverse(w,before,after,label){const z=w.data;eq(label+" complete before",z.before_utf8,before.raw);eq(label+" complete after",z.after_utf8,after.raw);eq(label+" before pin",z.before,before.pin);eq(label+" after pin",z.after,after.pin);
  let f=before.raw;for(const e of z.ordered_edits){test(label+" forward exact slice "+e.at_utf16,f.slice(e.at_utf16,e.at_utf16+e.before.length)===e.before);f=f.slice(0,e.at_utf16)+e.after+f.slice(e.at_utf16+e.before.length);}eq(label+" complete forward",f,after.raw);
  let b=after.raw;for(const e of [...z.ordered_edits].reverse()){test(label+" reverse exact slice "+e.at_utf16,b.slice(e.at_utf16,e.at_utf16+e.after.length)===e.after);b=b.slice(0,e.at_utf16)+e.before+b.slice(e.at_utf16+e.after.length);}eq(label+" complete reverse",b,before.raw);
 }
 inverse(d.source_inverse,d.prior_observer,d.source,"observer");inverse(d.plan_inverse,d.prior_plan,d.plan,"plan");
 const line=pin=>"const EXPECTED_PLAN="+JSON.stringify(pin)+";";
 let expected=d.prior_observer.raw.replace(line(d.prior_plan.pin),line(d.plan.pin));
 for(const [before,after]of [["Native32","Native34"],["NATIVE32","NATIVE34"],["native32","native34"]])expected=expected.replace(new RegExp(before+"(?![0-9])","g"),after);
 eq("entire source literal except namespace and plan pin",d.source.raw,expected);
 eq("original hash/UTF8 helpers literal",d.source.raw.slice(0,d.source.raw.indexOf("const EXPECTED_PLAN=")),d.prior_observer.raw.slice(0,d.prior_observer.raw.indexOf("const EXPECTED_PLAN=")));
 for(const literal of ['for(const t of plan.targets){','cmd.length===6','"SOURCE_PASS_TYPE_INCOMPLETE"','"UNKNOWN_AFTER_SOURCE_PROCESS_ENTRY"','"UNKNOWN_AFTER_SOURCE_CONSUMPTION"','"EXPLICIT_UNINVOKED"','"VERIFIED_PRE_ENTRY_FAILURE_ZERO_SOURCE_ENTRY"','"VERIFIED_INCOMPLETE_NATIVE_OUTPUT"','"VERIFIED_COMPLETE_PARTITION_WITH_ADMISSION_CANDIDATES"','"INVALID_EVIDENCE"'])test("literal partition gate "+literal,d.source.raw.includes(literal));
 test("same actual six-word compiler command",d.source.raw.includes('check(label+" six command words",Array.isArray(cmd)&&cmd.length===6)'));
 try{new Function(d.source.raw);test("syntax only; entry not invoked",true);}catch(e){test("syntax only; entry not invoked",false);}
 const built=Function(d.plan_builder.raw+";return makeNative34ObserverPlan;")()(d,H);eq("plan deterministic reconstruction",built,p);
 const derived=Function(d.deriver.raw+";return deriveNative34Observer;")()(d,H);eq("source deterministic reconstruction",derived.source,d.source.raw);eq("source inverse deterministic reconstruction",derived.inverse,d.source_inverse.data);
 const runtime=src=>src.split("\n").filter(line=>line.includes("const suffix="));
 eq("literal executable runtime statement",runtime(d.source.raw),runtime(d.prior_observer.raw));
 test("exact native311 runtime preserved",runtime(d.source.raw).length===1&&runtime(d.source.raw)[0].includes('"/native311-runtime-"'));
 eq("both prior observer completions and one valid result",{invocations:h.actual_observer_invocations,complete:h.complete_results,valid:h.valid_results},{invocations:2,complete:2,valid:1});
 eq("exact prior source-specific execution",h.native32_observer_execution,a.observer_execution);
 eq("first invalid adopted history",h.native32_first_invalid_observer_history,a.current_native32_observer_first_invalid);
 eq("first invalid complete result preserved",h.native32_first_invalid_observation,{history:d.invalid_history32.pin,entry:d.invalid_entry32.pin,receipt:d.invalid_receipt32.pin,result:d.invalid_observation32.pin,status:d.invalid_observation32.data.status,comparisons:d.invalid_observation32.data.comparisons,findings:d.invalid_observation32.data.findings,admissions:0});
 eq("first invalid twelve findings",h.native32_first_invalid_observation.findings.length,12);
 eq("exact prior repair inverse",h.native32_observer_repair_inverse,d.observer_repair_inverse32.pin);
 test("closed authority physical readback",d.authority_readback.data.status==="ALL_PATHS_MATCH"&&d.authority_readback.data.mismatches===0&&d.authority_readback.data.checks.every(x=>x.matched===true));
 eq("whole separate Native33 zero-entry history",h.native33_zero_entry_history,{closure:d.zero33.pin,history:d.zero33.data});
 eq("Native33 history leaves authority unchanged",d.zero33.data.unchanged_authority,{providers:d.actual192.pin,current:d.current1125.pin,adoption:d.adoption32.pin,ratification:d.ratification32.pin,object_bytes:103566304,provider_count:192,source_identity_count:1125});
 eq("Native33 created no adoption",d.zero33.data.new_adoption_created,false);
 eq("Native33 had no observer or adopter",{observer:d.zero33.data.execution.actual_observer_invocations,adopter:d.zero33.data.execution.actual_adopter_invocations},{observer:0,adopter:0});
 eq("Native33 had no source or type entries",{source:d.zero33.data.execution.source_compiler_invocations,type:d.zero33.data.execution.imported_type_invocations},{source:0,type:0});
 eq("Native33 complete original membership",d.zero33.data.original.files.map(x=>x.path),["ACTIVATE.json","ACTIVATION_CUSTODY.json","CONTROLLER_FAILURE.json"]);
 eq("same five unentered source identities",d.zero33.data.source_dispositions.map(x=>({module:x.module,source:x.source})),p.targets.map(x=>({module:x.module,source:x.source})));
 eq("same frozen Root zero-entry locator",p.baseline.native33_zero_entry_closure,d.zero33.pin);
 test("No invented Native33 adoption or ratification",!Object.keys(p.baseline).some(k=>/^native33_(adoption|ratification)$/.test(k)));
 return{schema:"P196_NATIVE34_OBSERVER_PREPARATION_STATIC_CHECKS_V1",status:findings.length?"OPEN_FINDINGS":"CLOSED_PREPARATORY_OBSERVER_STATIC",subject:{source:d.source.pin,plan:d.plan.pin,manifest:d.manifest.pin},comparisons:checks.length,findings,checks,execution:{actual_observer_invocations:0,compiler_invocations:0,provider_invocations:0,actual_adopter_invocations:0,original_endpoint_requests:0,ref_actions:0}};
}
