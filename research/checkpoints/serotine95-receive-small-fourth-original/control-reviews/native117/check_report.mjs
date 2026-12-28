export function checkSmallFourthControlReport(report,current,I,H){
 const checks=[],check=(id,x)=>checks.push({id,passed:!!x}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),contract=JSON.parse(I.files.contract.content);
 check("runtime-schema",report.schema===contract.report_schema&&report.status==="PASS");
 check("runtime-required-fields",contract.required_report_fields.every(k=>Object.hasOwn(report,k)));
 check("actual-source",report.source_commit===current.source_commit&&report.source_commit==="d7d4edbcd5e43ff21dfb523a6e7a1af48777cd2f");
 check("non-author-current-reviewer",report.reviewer==="native117_retry /root/native117_retry"&&report.reviewer!==contract.author);
 check("prior-authorship-disclosure",report.independence_disclosure.includes("prior W11 receiver baseline")&&report.independence_disclosure.includes("previous native118 preparation"));
 check("returned-checks",report.checks_passed===current.passed&&current.passed===326&&report.checks_failed===current.failed&&current.failed===0);
 for(const [field,key] of [["receiver","receiver"],["validator","validator"],["workflow","workflow"],["prepared_plan","plan"]])check("runtime-pin:"+field,report[field+"_sha256"]===H(I.files[key].content).sha256&&eq(report[field+"_pin"],H(I.files[key].content)));
 check("ten-findings",report.findings.length===10&&report.findings.every(x=>x.status==="PASS"&&x.finding.length>150&&x.evidence.every(k=>I.files[k])));
 check("complete-inputs",report.complete_input_count===35&&report.complete_input_bytes===Object.values(I.files).reduce((n,r)=>n+H(r.content).bytes,0));
 check("one-two-ten-118-selection",report.exact_selection.providers===1&&report.exact_selection.full_endpoints===2&&report.exact_selection.selected_members===10&&report.exact_selection.historical_providers===118);
 check("measured-object",report.exact_selection.object_bytes===10447616&&report.exact_selection.prospective_providers===119);
 check("separate-author-formal-evidence",report.author_checks.current_passed===88&&!report.author_checks.reviewer_executed_author_checker&&report.qualification.includes("neither was rerun"));
 check("documentary-correction-disclosed",report.correction_attribution.includes("R134")&&report.author_checks.initial_omitted_documentary_evidence_check===true);
 check("reviewer-corrections-visible",report.reviewer_only_adjustments.length===2);
 check("forbidden-actions-zero",Object.values(report.boundary).every(x=>x===0));
 check("original-problem-unresolved",report.original196_status==="UNDECIDED");
 check("control-only",report.qualification.includes("not a receiver execution")&&report.qualification.includes("Root owns activation"));
 return {schema:"p196-small-fourth-native117-report-contract-v1",passed:checks.filter(x=>x.passed).length,failed:checks.filter(x=>!x.passed).length,checks};
}