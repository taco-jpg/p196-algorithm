function checkNative15ObserverAndAdopterPreparation(d,H){
 const checks=[],eq=(a,b)=>H.equal(a,b),ck=(name,pass)=>checks.push({name,pass:!!pass});
 const p=d.plan.data,m=d.manifest.data,B=JSON.parse(d.adopter.raw.match(/^const NATIVE15_ADOPTION_BINDINGS=(.+);$/m)[1]),prior=d.prior_plan.data,rows=d.providers.data.providers,ad=d.prior_adoption.data;
 for(const [name,w] of Object.entries(d.documents))ck("Whole immutable document "+name,eq(H.textPin(w.raw),w.pin));
 for(const [name,inv] of Object.entries(d.inverses)){
  let f=inv.before_utf8,r=inv.after_utf8,ok=true;
  for(const e of inv.ordered_edits){if(f.slice(e.at_utf16,e.at_utf16+e.before.length)!==e.before){ok=false;break;}f=f.slice(0,e.at_utf16)+e.after+f.slice(e.at_utf16+e.before.length);}
  ck(name+" complete forward bytes",ok&&f===inv.after_utf8&&eq(H.textPin(f),inv.after));
  ok=true;for(const e of [...inv.ordered_edits].reverse()){if(r.slice(e.at_utf16,e.at_utf16+e.after.length)!==e.after){ok=false;break;}r=r.slice(0,e.at_utf16)+e.before+r.slice(e.at_utf16+e.after.length);}
  ck(name+" complete reverse bytes",ok&&r===inv.before_utf8&&eq(H.textPin(r),inv.before));
 }
 const normalize=s=>s.replace(/^const EXPECTED_PLAN=.+;$/m,"const EXPECTED_PLAN=EXACT_PLAN;").replaceAll("NATIVE15","NATIVE14").replaceAll("native15","native14").replaceAll("Native15","Native14");
 ck("Whole observer gate literal outside exact current identity and plan constant",normalize(d.observer.raw)===normalize(d.prior_observer.raw));
 ck("Immutable exact preparatory observer plan",d.observer.raw.includes("const EXPECTED_PLAN="+JSON.stringify(d.plan.pin)+";"));
 ck("Plan schema current15",p.schema==="P196_FINITE196_NATIVE15_OBSERVER_PLAN_V1");
 ck("Exact controller manifest and workflow",eq([p.frozen.controller,p.frozen.manifest,p.frozen.workflow],[d.controls.controller,d.manifest.pin,d.controls.workflow]));
 ck("Exact current138 counts and1044 consumption",eq(p.counts,m.counts)&&p.excluded_source_count===1044);
 ck("Complete exact native baseline",eq(p.baseline,m.baseline));
 ck("Literal old authority baseline",Object.keys(prior.baseline).every(k=>eq(p.baseline[k],prior.baseline[k])));
 ck("Exact current138 authority",eq(p.baseline.actual138,d.providers.pin)&&eq(p.baseline.native14_adoption,d.prior_adoption.pin)&&eq(p.baseline.current1044,d.current.pin));
 ck("Native14 actual prior partition",ad.schema==="P196_FINITE196_NATIVE14_ROOT_ADOPTION_V1"&&ad.complete_batch&&ad.comparisons===662&&eq(ad.findings,[]));
 ck("Prior actual observer exact",eq(p.prior_actual_authority,{adoption:d.prior_adoption.pin,observer:d.prior_observer.pin,observer_plan:d.prior_plan.pin,observation:ad.observer_result,comparisons:ad.comparisons,findings:0}));
 ck("All138 actual provider rows available",rows.length===138&&rows.reduce((n,r)=>n+r.object.bytes,0)===76907488);
 ck("First135 whole restore projections literal",JSON.stringify(p.expected_restore.providers.slice(0,135))===JSON.stringify(prior.expected_restore.providers));
 for(let i=0;i<rows.length;i++){
  const r=rows[i],want={module:r.module,source:r.source,object:r.object,imports:r.imports,qualification:Object.fromEntries(["status","kind","qualification"].filter(k=>Object.prototype.hasOwnProperty.call(r,k)).map(k=>[k,r[k]])),provider_compiler_invocations:0,prior_type_reexecutions:0};
  ck("Exact current provider projection "+i,eq(p.expected_restore.providers[i],want));
 }
 ck("Complete restore contract",eq({...p.expected_restore,providers:[]},{authority:m.baseline,providers:[],provider_count:138,object_bytes:76907488,provider_compiler_invocations:0,prior_type_reexecutions:0,old_original_endpoint_requests:0,old_archive_downloads:0}));
 ck("Held BaseSafety source/type origins literal",eq(p.held_base_safety_actual_authority,prior.held_base_safety_actual_authority)&&eq(p.expected_restore.providers[129],prior.expected_restore.providers[129]));
 ck("Native11 remains historical zero-entry",eq(p.historical_native11_pre_entry,prior.historical_native11_pre_entry));
 ck("All four exact frozen targets",eq(p.targets,m.build_order)&&p.targets.length===4);
 for(let i=0;i<p.targets.length;i++){const t=p.targets[i],x=d.targets[i];
  ck("Source identity "+i,eq(t.source,x.source.pin)&&eq(t.api,x.API.pin)&&eq(t.peer,x.peer.pin));
  ck("Full imported-type identity "+i,eq(t.public_type_audit.source,x.driver.pin)&&t.public_type_audit.public_type_count===x.API.data.public_types.length);
  ck("Ordered source/type audits "+i,eq(t.audits,t.public_type_audit.audits)&&t.audits.length===x.API.data[(x.api_ordered_audits_path)[0]].length);
  ck("Exact source peer representation "+i,t.peer_identity_layout===x.peer_identity_layout&&eq(t.peer_findings_check,x.peer_findings_check));
 }
 ck("Native verified-input exact projection",eq(p.expected_inputs_verified,{manifest:d.manifest.pin,baseline:m.baseline,verified:m.build_order.map(t=>({module:t.module,source:t.source,driver:t.public_type_audit.source,API:t.api,peer:t.peer})),counts:m.counts,excluded_source_count:1044,prior_qualification_scope_unchanged:true,old_source_type_provider_invocations:0,old_original_endpoint_requests:0}));
 for(const k of ["limits","expected_runtime","allowed_axioms","official_sdk_modules","original_hash_utf8_helpers","execution"])ck("Inherited observer "+k+" literal",eq(p[k],prior[k]));
 ck("Observer interface exact source/plan",eq(d.schema.data.source,d.observer.pin)&&eq(d.schema.data.plan,d.plan.pin));
 ck("Observer interface exact counts",eq(d.schema.data.counts,p.counts)&&eq(d.schema.data.structure_projection_count_contract.current_order,[0,0,0,0]));
 ck("Original evidence current schema only",p.input_contract.schema==="P196_FINITE196_NATIVE15_OBSERVER_INPUT_V1"&&p.input_contract.custody_schema==="P196_FINITE196_NATIVE15_ROOT_CUSTODY_V1");
 const expectedNull=["frozen.control_peer","frozen.release","frozen.activation","original_activation.stage_commit","original_activation.peer","original_activation.release","expected_run.id","expected_run.head","expected_run.stage","expected_run.job_id","root_stage_readback"];
 if(d.preparatory){for(const path of expectedNull)ck("Unbound actual origin "+path,path.split(".").reduce((v,k)=>v[k],p)===null);ck("Exact preparatory unbound fields",eq(p.unbound_fields,expectedNull));}
 ck("First-only and exact copy-step name",p.expected_run.attempt===1&&p.expected_run.run_number===1&&p.expected_run.job_name==="preserve-original-bytes"&&p.expected_run.source_step==="Copy138 exact existing objects and verify frozen fresh Lean sources");
 ck("Adopter whole source pin",eq(H.textPin(d.adopter.raw),d.adopter.pin));
 ck("Adopter current plan/source/schema",eq([B.plan,B.observer,B.observer_schema],[d.plan.pin,d.observer.pin,d.schema.pin]));
 ck("Adopter prior authority exact",eq([B.prior_providers,B.prior_consumption,B.prior_adoption],[d.providers.pin,d.current.pin,d.prior_adoption.pin]));
 ck("Adopter parent schema exact",eq(B.parent_schemas,{providers:d.providers.data.schema,current:d.current.data.schema,adoption:d.prior_adoption.data.schema}));
 ck("Adopter exact counts",eq(B.expected_counts,p.counts));
 ck("Adopter Native11 historical record literal",eq(B.historical_native11_pre_entry,p.historical_native11_pre_entry));
 ck("Adopter separate held source/type authority",eq(B.prior_held_base_safety_adoption,ad.prior_held_base_safety_adoption)&&eq(B.prior_native12_adoption,ad.prior_native12_adoption));
 ck("Actual138 retains previous135",eq(d.providers.data.retained_actual135,p.baseline.actual135)&&eq(ad.prior_actual135,p.baseline.actual135));
 ck("Separate held adoption selector matches actual Native14 schema",d.adopter.raw.includes('exact(priorAdoption.prior_held_base_safety_adoption,B.prior_held_base_safety_adoption,"prior Native14 retained held admission");'));
 ck("Helper requires bound final Root observer peer before input reads",d.adopter.raw.indexOf('require(pinOK(B.observer_peer),"final Root observer peer is bound");')<d.adopter.raw.indexOf("const plan=read("));
 ck("No actual helper peer presumed",B.observer_peer===null);
 ck("No actual evidence presumed",Object.values(B.actual_evidence).every(v=>v===null));
 ck("Complete literal138 provider retention",d.adopter.raw.includes('exact(providers.slice(0,138),prior.providers,"first138 complete rows remain literal");'));
 ck("Actual consumed-source count only",d.adopter.raw.includes('exact(ids.length,1044+consumed.length,"only actually consumed fresh identities added");'));
 ck("No full-success assumption",d.adopter.raw.includes("const totalProviders=138+admissions.length")&&d.adopter.raw.includes("source_and_type_admissions:admissions,rejected_sources:rejected,consumed,uninvoked"));
 const preA=d.adopter.raw.slice(0,d.adopter.raw.indexOf("const NATIVE15_ADOPTION_BINDINGS")),preB=d.prior_adopter.raw.slice(0,d.prior_adopter.raw.indexOf("const NATIVE14_ADOPTION_BINDINGS"));
 ck("Original hash and UTF8 helpers remain literal",preA===preB);
 ck("Data-only helper interface exact",eq(d.adopter_interface.data.subject.helper,d.adopter.pin)&&eq(d.adopter_interface.data.fixed_bindings,B));
 ck("Data-only helper preserves future unbound evidence",eq(d.adopter_interface.data.actual_evidence_binding.observation,null)&&d.adopter_interface.data.validation_scope.helper_invocations===0);
 const findings=checks.filter(x=>!x.pass);return{schema:"P196_NATIVE15_OBSERVER_ADOPTER_PREPARATION_STATIC_CHECKS_V1",status:findings.length?"FINDINGS":"ALL_EXACT_PREPARATORY_STATIC_CHECKS_PASS",comparisons:checks.length,findings,checks,observer_invocations:0,adopter_invocations:0,native_invocations:0,old_endpoint_requests:0,ref_actions:0,synthetic_replays:0};
}

function checkNative15FinalObserverBindings(d,H){
 const r=checkNative15ObserverAndAdopterPreparation(d,H),checks=r.checks,ck=(name,pass)=>checks.push({name,pass:!!pass}),same=H.equal,p=d.plan.data,B=JSON.parse(d.adopter.raw.match(/^const NATIVE15_ADOPTION_BINDINGS=(.+);$/m)[1]);
 const peer=d.root_peer.data,release=d.root_release.data,activation=d.root_activation.data;
 const origin={id:53170684688,job_id:164651872989,head:"5d0a3b638e3e1c531ee459289b17cdc346c7b567",stage:"ec82f14cf2d097aedb7b5ee5325c67c3d0453158",attempt:1,run_number:1,job_name:"preserve-original-bytes",source_step:"Copy138 exact existing objects and verify frozen fresh Lean sources"};
 ck("Exact Root-supplied run job head stage",same(p.expected_run,origin));
 ck("All original-runtime fields bound",same(p.unbound_fields,[])&&p.status==="FROZEN_CURRENT_NATIVE15_ORIGINAL_IDENTITIES_COMPLETE_TERMINAL_EVIDENCE_PENDING");
 ck("Exact whole original activation",same(p.original_activation,activation)&&same(p.frozen.activation,d.root_activation.pin));
 ck("Closed independent executable peer",peer.status==="CLOSED_COMPACT_FINITE196_NATIVE15_CONTROL"&&same(peer.findings,[])&&same(p.frozen.control_peer,d.root_peer.pin));
 for(const k of ["controller","manifest","workflow"])ck("Exact original control "+k,same(peer.subject[k],p.frozen[k])&&same(release[k],p.frozen[k])&&same(activation[k],p.frozen[k]));
 ck("Exact flat Root release",release.status==="ROOT_RELEASED_FIXED_FRESH_SOURCE_NATIVE_BATCH"&&same(release.peer,d.root_peer.pin)&&same(p.frozen.release,d.root_release.pin));
 ck("Activation sole-stage exact identities",activation.stage_commit===origin.stage&&same(activation.peer,d.root_peer.pin)&&same(activation.release,d.root_release.pin)&&activation.automatic_retry_allowed===false);
 ck("Activation exact full source/type/audit counts",activation.source_count===4&&activation.full_public_type_count===18&&activation.ordered_audit_count===13&&activation.prior_provider_compiler_invocations_authorized===0);
 ck("Root physical staging full-readback authority",d.root_stage_readback.data.status==="ALL_PATHS_MATCH"&&same(p.root_stage_readback,d.root_stage_readback.pin));
 ck("Interface exact live original identifiers",d.schema.data.root_custody.run_id===origin.id&&d.schema.data.root_custody.job_id===origin.job_id&&d.schema.data.root_custody.head===origin.head);
 ck("Adopter same exact final original origin",same(B.origin,{run_id:origin.id,job_id:origin.job_id,head:origin.head,stage:origin.stage,attempt:1,run_number:1}));
 ck("Actual observation remains pending in adopter",B.observer_peer===null&&Object.values(B.actual_evidence).every(x=>x===null));
 const findings=checks.filter(x=>!x.pass);return{...r,schema:"P196_NATIVE15_FINAL_OBSERVER_AND_ORIGIN_BOUND_ADOPTER_STATIC_CHECKS_V1",status:findings.length?"FINDINGS":"ALL_EXACT_FINAL_ORIGIN_STATIC_CHECKS_PASS",comparisons:checks.length,findings,checks};
}