async function(){
 const a=load("Root190Original04a37to45Audit"),i=load("Root190Original04a37to45Index"),V=eval("("+load("Root188CreateVerifiedTextBlobFunction")+")");
 const checks=[...a.module_reviews.flatMap(r=>r.checks),...a.module_reviews.flatMap(r=>r.controller_admission.checks),...a.worker_qualification.unchanged_common_pin_checks,...a.scope_checks,...a.physical_checks,...a.coverage.checks];
 if(checks.length!==417||checks.some(x=>x.pass!==true)||a.check_count!==417||i.check_count!==417||a.status!=="CLOSED_FRESH_ORIGINAL_NINE_PASS"||i.status!==a.status)throw Error("Exact closed417 binding");
 const status="CLOSED_ORIGINAL_NINE_PASS_NORMALIZED_CHECK_LAYOUT";
 const n={...a,status,original_status:a.status,checks,check_count:checks.length,normalization:{status:"STRUCTURAL_ONLY_NO_NATIVE_OR_SOURCE_CHANGE",original_index:load("Root190Original04a37to45IndexPin"),original_logical_report:load("Root190Original04a37to45AuditLogicalPin"),complete_original_bodies_transport:i.full_report,normalizer:load("Root190Normalize04aNinePublishedPin"),retained_semantics:"All nine complete original module/controller reviews and all417 checks unchanged; complete original bodies remain in the exact four ordinary parts."}};
 delete n.raw_original_bodies_by_git;delete n.physical_directory_responses;
 await V(JSON.stringify(n,null,2)+"\n","Root190Original04aNineNormalizedAudit");
 const ni={...i,status,original_status:i.status,check_count:checks.length,full_report:load("Root190Original04aNineNormalizedAuditPin"),original_index:load("Root190Original04a37to45IndexPin"),original_full_report:i.full_report,normalizer:load("Root190Normalize04aNinePublishedPin")};
 await V(JSON.stringify(ni,null,2)+"\n","Root190Original04aNineNormalizedIndex");
 return {audit:load("Root190Original04aNineNormalizedAuditPin"),index:load("Root190Original04aNineNormalizedIndexPin"),original_checks:417};
}
