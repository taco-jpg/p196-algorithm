function checkSixteenReport(R,C,H){
 const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const K=JSON.parse(C.documentary_reads.find(x=>x.path.endsWith("/CONTROL_REVIEW_CONTRACT.json")).content),core="352d7f495ed5114d511be9e7fa317c8d497843c3";
 add("exact native report schema",R.schema==="p196-r95-affine-nine-consumers-control-review-v1");
 add("exact native report status",R.status==="CONTROL_SOURCE_PASS_NATIVE_PENDING");
 add("exact reviewed core",R.reviewed_commit===core&&R.source_snapshot===core&&K.reviewed_commit===core);
 add("sixteen new modules",R.new_module_count===16&&R.ordered_modules.length===16);
 add("seventeen complete endpoints",R.new_endpoint_count===17&&R.endpoint_counts.reduce((a,b)=>a+b,0)===17);
 add("forty-eight new stages",R.new_native_stages===48);
 add("six old imported modules",R.old_module_count===6);
 add("exact ordered descriptor",R.target_descriptor_sha256==="a54965de5dcf19d0a6319394486e1e0961678dad9500bd280a685938eb785b71");
 add("source/API genuine reviews preserved",R.source_api_reviews_preserved===true);
 add("source/audit copies unchanged",R.source_audit_changed===false);
 add("zero blockers/current failures",Array.isArray(R.blockers)&&R.blockers.length===0&&R.checks_failed===0);
 add("828 executed current checks",R.checks_passed===828&&R.checks.length===828&&R.checks.every(x=>x.pass===true));
 add("748 plus80 independent components",R.check_components.independent_core===748&&R.check_components.independent_binding_final===80);
 add("actual binding/final identities",R.final_binding_commit==="12c9eba47edd8fb2d785e994030fa23683e85eaa"&&R.final_documentary_commit==="ab3aa1564089368965b4f82410450f45ae5c39de");
 add("184 current plus3 historical versions",R.complete_current_versions===184&&R.historical_before_image_versions===3);
 add("58 measured accepted exclusions",R.accepted_exclusions===58);
 add("111 exact old grafts",R.original_grafts===111&&R.old_original_member_subtree==="62b1b5611cee8407d8cb129424e0f6cb4cfefdfc");
 add("no Lean/native acceptance implied",R.native_acceptance===false&&R.current_native_approval===false&&R.original196_status==="UNDECIDED");
 add("all prohibited operations remain zero",Object.values(R.operations).every(x=>x===0));
 add("source and historical control authorship disclosed",typeof R.independence.historical_contributions==="string"&&R.independence.historical_contributions.includes("R126")&&R.independence.current_control_authorship.includes("Incoming")&&R.independence.ancestry_assistance.length>50);
 add("17 substantive findings, no source correction",R.findings.length===17&&R.findings.every(x=>x.result.startsWith("PASS")));
 add("520 author and27 preparer checks separate",R.author_preparation_result.checks_passed===520&&R.preparer_documentary_result.checks_passed===27&&R.checks_passed===R.check_components.independent_core+R.check_components.independent_binding_final);
 for(const[role,p]of Object.entries(K.roles)){
  add("native "+role+" exact contract",eq(R[role],p));
  const h=H(C.files[p.path.slice(C.gate.length+1)]);
  add("native "+role+" actual complete bytes",R[role].bytes===h.bytes&&R[role].sha256===h.sha256&&R[role].git_blob===h.git_blob&&R[role].path===p.path);
 }
 return{schema:"p196-r126-sixteen-independent-report-contract-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks};
}
