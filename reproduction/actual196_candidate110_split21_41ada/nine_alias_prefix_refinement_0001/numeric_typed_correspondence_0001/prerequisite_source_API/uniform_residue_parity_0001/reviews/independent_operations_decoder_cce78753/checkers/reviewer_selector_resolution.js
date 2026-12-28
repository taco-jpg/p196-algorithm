return function resolveOnlyTwoUniformReviewerSelectors(source,prior){
 const rows=[],eq=(id,a,b)=>rows.push({id,status:JSON.stringify(a)===JSON.stringify(b)?"PASS":"FAIL",actual:a,expected:b});
 const count=/^PROTECTED_COUNT = int\('(\d+)'\)$/m.exec(source);
 const direct=/need\(direct == inventory\['direct_p196_imports'\] ==\s*(\["[^"]+"\])/m.exec(source);
 eq("run_first_compile.py/paths",count?Number(count[1]):null,35);
 eq("run_first_compile.py/direct_import",direct?JSON.parse(direct[1]):null,["P196.FoldedDFAMonitor.FinitePrefixCertificate.Core"]);
 return {schema:"p196.independent.uniform_residue_parity.reviewer_selector_resolution.v1",prior_check_record:prior,reason:"The reviewer assumed a plain integer literal and single quotes. The current accepted source spells the count as int('35') and the direct-import list with double quotes. Only these two failed selectors are corrected; all 117 successful source checks remain adopted.",source_changed:false,prior_successes_replayed:0,rows,pass:rows.filter(x=>x.status==="PASS").length,fail:rows.filter(x=>x.status==="FAIL").length,subject_calls:0};
};
