function checkFrontierNative48Authority(I,H){
 const checks=[],ck=(name,ok)=>checks.push({name,ok:!!ok}),eq=(a,b)=>H.equal(a,b),O=Object.fromEntries(Object.entries(I.documents).map(([k,w])=>[k,k==="prior_controller47"?w.raw:JSON.parse(w.raw)]));
 for(const [k,w]of Object.entries(I.documents))ck("whole current authority document "+k,eq(H.textPin(w.raw),w.pin));
 const C=JSON.parse(I.component.raw),M=JSON.parse(I.input_map.raw),A=O.adoption47,P=O.providers233,R=O.ratification47,T=O.current1189;
 for(const k of ["component","input_map","builder","block","expected_checks"])ck(k+" whole pin",eq(H.textPin(I[k].raw),I[k].pin));
 ck("component exact builder",eq(C.builder,I.builder.pin));ck("component exact block",eq(C.block,I.block.pin));ck("component exact input",eq(C.input_map,I.input_map.pin));ck("component expected checks",eq(C.checks,I.expected_checks.pin));
 ck("35 complete documents",Object.keys(I.documents).length===35&&C.whole_documents===35);
 ck("11045721 whole document bytes",Object.values(I.documents).reduce((n,w)=>n+w.pin.bytes,0)===11045721&&C.whole_document_bytes===11045721);
 for(const [role,pin]of Object.entries(M.documents)){
  ck(role+" exact input-map pin",eq(pin,I.documents[role].pin));
  ck(role+" exact baseline pin",eq(M.baseline[M.document_baseline_roles[role]],pin));
 }
 for(const [k,role]of Object.entries({providers:"providers233",current:"current1189",adoption:"adoption47",ratification:"ratification47"}))ck("ratified authority "+k,eq(C.authority[k],I.documents[role].pin));
 ck("ratification actual233 status",R.status==="ROOT_RATIFIED_ACTUAL47_FOUR_SOURCE_AND_TYPE_ADMISSIONS_ON_LITERAL229");
 ck("Root postcheck all63 pass",O.adopter_postcheck.comparisons===63&&O.adopter_postcheck.findings.length===0&&O.adopter_postcheck.checks.every(c=>c.pass===true));
 ck("Root exact recorded output counts",R.counts.providers===233&&R.counts.exclusions===1189&&R.counts.total_object_bytes===134077296&&R.counts.new_public_types===13);
 ck("first229 complete provider rows literal",eq(P.providers.slice(0,229),O.prior_providers229.providers));
 ck("four actual appended rows",eq(P.providers.slice(229),A.source_and_type_admissions)&&P.providers.length===233);
 ck("exact prior/current consumption union",eq(T.excluded_source_ids,[...new Set([...O.prior_current1183.excluded_source_ids,...A.consumed.map(r=>r.source.git_blob)])].sort()));
 ck("exact consumed indexes",eq(A.consumed.map(r=>r.index),[0,1,3,5,6,8]));
 ck("exact uninvoked indexes",eq(A.uninvoked.map(r=>r.index),[2,4,7,9]));
 ck("exact rejected indexes",eq(A.rejected_sources.map(r=>r.index),[1,5]));
 ck("13 accepted complete types",P.providers.slice(229).reduce((n,r)=>n+r.public_types,0)===13);
 ck("accepted binary byte increment",P.providers.slice(229).reduce((n,r)=>n+r.object.bytes,0)===1988896);
 for(let j=0;j<4;j++){
  const p=P.providers[229+j],o=O.observation.admitted_candidates[j],f=O.frozen_manifest47.build_order[p.index],r=R.admitted_modules[j];
  ck("admission "+j+" exact original index",p.index===[0,3,6,8][j]);
  for(const k of ["module","source","driver","object"])ck("admission "+j+" "+k,eq(p[k],o[k])&&eq(p[k],r[k]));
  ck("admission "+j+" original frozen source",eq(p.source,f.source));
  ck("admission "+j+" exact full driver",eq(p.driver,f.public_type_audit.source));
  ck("admission "+j+" full public types",p.public_types===f.public_type_audit.public_type_count);
  ck("admission "+j+" both exact audit lists",eq(p.ordered_source_audits,f.audits)&&eq(p.ordered_type_audits,f.audits));
 }
 ck("prospective rejected/uninvoked objects excluded",[...A.rejected_sources,...A.uninvoked].every(r=>!P.providers.some(p=>p.source.git_blob===r.source.git_blob)));
 ck("exact previous observer retained",eq(A.prior_native46_observer_result,O.prior_adoption46.observer_result));
 ck("exact previous activation consumer retained",eq(A.prior_native46_activation_consumer_reuse,O.prior_adoption46.current_native46_activation_consumer_reuse));
 ck("Root retained historical field count",O.adopter_postcheck.historical_fields_literal===216);
 ck("Root actual observer result unchanged",eq(R.actual_observer_result,I.documents.observation.pin));
 ck("Root actual adopter result unchanged",eq(R.actual_adopter_result,I.documents.adopter_result.pin));
 ck("whole observer current calls once",O.observer_receipt.actual_observer_invocations===1&&O.observer_receipt.source_compiler_invocations===0);
 ck("whole adopter current calls once",O.adopter_receipt.actual_adopter_invocations===1&&O.adopter_receipt.source_compiler_invocations===0);
 ck("actual and prepared checkpoint differ",A.origin.stage!==A.current_native47_publication_history.prepared_checkpoint.commit&&A.current_native47_publication_history.actual_parent_equals_prepared_checkpoint===false);
 ck("original run identity",A.origin.run_id===53331806852&&A.origin.job_id===165163851540&&A.origin.head==="4b7c22667c7dcebeae7ba4d5bce5a8f3cb7c9b3f");
 ck("actual data gate distinct from original compiler",O.validation_receipt.origin.run!==A.origin.run_id&&O.validation_result.execution.source_compiler_invocations===0);
 ck("all original binary members retained",O.member_readback.binary_members===8&&O.member_readback.checks.filter(c=>c.encoding==="base64").length===8);
 ck("caller exact prior manifest",eq(C.caller.prior_manifest,I.documents.frozen_manifest47.pin)&&C.caller.preload==="prior_manifest47");
 ck("selection remains caller-owned",M.selection==="CALLER_OWNS_EXACT_SELECTION_COUNTS_AND_FRESHNESS"&&C.caller.selection_independent===true);
 ck("block binds literal provider variable",I.block.raw.endsWith('    providers = providers48["providers"]\n'));
 ck("builder only pure static model entry points",I.builder.raw.includes("function native48AuthorityModel(d,H)")&&I.builder.raw.includes("function validateNative48AuthorityComponent(d,H)"));
 ck("component cannot claim original196 closure",R.global_status.original196==="OPEN"&&A.global_status.Decimal196Conjecture==="OPEN");
 return{schema:"P196_FRONTIER_NATIVE48_AUTHORITY_INDEPENDENT_CHECKS_V1",comparisons:checks.length,findings:checks.filter(c=>!c.ok),checks,execution:{actual_authority_gate:0,validator:0,observer:0,adopter:0,native:0,compiler:0,original_endpoint:0,ref_mutations:0}};
}