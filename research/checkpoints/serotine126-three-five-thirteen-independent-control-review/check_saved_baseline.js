function checkSavedBaselineAndAcceptance(input,H){
 const C=[],a=(id,ok)=>C.push({id,status:ok?"PASS":"FAIL"});
 const eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y),r=input.result,s=input.executed_scope,b=input.baseline_scope;
 a("saved result complete native status",r.status==="TRANSCRIPT_VALID_FULL_NATIVE_RESULT");
 a("actual saved receipt passed 429 checks",r.checks_passed===429&&r.checks_failed===0&&r.blockers.length===0);
 a("actual full four-module acceptance",r.full_cohort_native_acceptance===true&&r.accepted_module_count===4&&r.accepted_endpoint_count===4&&r.native_stage_count===12);
 a("actual four accepted identities match executed scope",eq(r.verified_accepted_modules,s.targets.map(x=>x.module)));
 a("saved acceptance has no failed or unattempted modules",r.partition.failed.length===0&&r.partition.unattempted.length===0&&r.partition.incomplete_unaccepted.length===0);
 a("executed immutable source core is exact reviewed baseline",s.source_commit===input.baseline_core);
 a("executed scope preserves exact baseline selected descriptors",eq(s.targets,b.targets));
 a("executed original restoration remains six import-only modules",s.old_module_count===6&&s.old_builds===0&&s.old_replays===0);
 for(const entry of r.accepted){
  const t=s.targets.find(x=>x.module===entry.module);
  a(entry.module+" accepted source digest and complete full type count",!!t&&entry.source_bytes===t.source_bytes&&entry.source_sha256===t.source_sha256&&entry.explicit_imported_types===t.explicit_imported_types&&eq(entry.endpoints,t.endpoints));
  a(entry.module+" strict compile replay and audit receipts all PASS",entry.stage_receipts.length===3&&entry.stage_receipts.every(x=>x.status==="PASS")&&entry.stage_receipts.map(x=>x.name.split("-").slice(1).join("-")).join(",")==="compile,replay,audit");
  a(entry.module+" accepted object metadata only",entry.object.bytes>0&&/^[0-9a-f]{64}$/.test(entry.object.sha256));
  a(entry.module+" no old proof replay or new canonical credit",entry.old_module_builds===0&&entry.old_module_replays===0&&entry.old_mathematical_credit===0&&entry.canonical_verifier_invoked===false&&entry.ledger_written===false);
 }
 a("prior forty-eight exclusions are unique",input.prior_exclusions.length===48&&new Set(input.prior_exclusions).size===48);
 a("current fifty-two exclusions are exactly prior set plus four actual acceptances",eq(input.expected_exclusions,input.prior_exclusions.concat(r.verified_accepted_modules))&&input.expected_exclusions.length===52&&new Set(input.expected_exclusions).size===52);
 a("none of three current proposed targets is accepted",input.selected_modules.length===3&&input.selected_modules.every(x=>!input.expected_exclusions.includes(x)));
 for(const label of ["peer","root"]){
  const report=input.reviews[label];
  a("baseline "+label+" is actual valid current control report",report.schema==="p196-r95-affine-nine-consumers-control-review-v1"&&report.status==="CONTROL_SOURCE_PASS_NATIVE_PENDING"&&report.reviewed_commit===input.baseline_core&&report.checks_failed===0&&report.blockers.length===0);
  a("baseline "+label+" full module endpoint and stage counts",report.new_module_count===4&&report.new_endpoint_count===4&&report.new_native_stages===12&&report.old_module_count===6);
  a("baseline "+label+" exact target descriptor",report.target_descriptor_sha256===input.descriptor);
 }
 a("actual source-contract result retained",input.source_contract_result.checks_passed===68&&input.source_contract_result.checks_failed===0&&input.source_contract_result.current_control_approval===false);
 return {schema:"p196-r126-current-four-saved-baseline-check-v1",status:C.every(x=>x.status==="PASS")?"SAVED_BASELINE_AND_ACCEPTANCE_AUTHENTICATED_CORE_PENDING":"REVIEWER_CHECK_FAILURE",checks_passed:C.filter(x=>x.status==="PASS").length,checks_failed:C.filter(x=>x.status==="FAIL").length,checks:C,failed_checks:C.filter(x=>x.status==="FAIL"),current_control_approval:false};
}