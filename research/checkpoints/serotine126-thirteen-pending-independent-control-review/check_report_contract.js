function checkThirteenReport(R,C,H){
 const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const K=JSON.parse(C.documentary_reads["CONTROL_REVIEW_CONTRACT.json"].content),core="32772e912f4900c5b3c3b96860ffa14792f24269";
 add("exact native report schema",R.schema==="p196-r95-affine-nine-consumers-control-review-v1");
 add("exact native report status",R.status==="CONTROL_SOURCE_PASS_NATIVE_PENDING");
 add("exact reviewed core",R.reviewed_commit===core&&R.source_snapshot===core&&K.reviewed_commit===core);
 add("thirteen new modules",R.new_module_count===13&&R.ordered_modules.length===13);
 add("fourteen complete endpoints",R.new_endpoint_count===14&&R.endpoint_counts.reduce((a,b)=>a+b,0)===14);
 add("thirty-nine new stages",R.new_native_stages===39);
 add("six old imported modules",R.old_module_count===6);
 add("exact ordered descriptor",R.target_descriptor_sha256==="44a0a00861b86d431c5cbf9dc0b6445c8fed683293ebb2f3d35e50a4a6fa79ff");
 add("source/API genuine reviews preserved",R.source_api_reviews_preserved===true);
 add("source/audit copies unchanged",R.source_audit_changed===false);
 add("zero blockers/current failures",Array.isArray(R.blockers)&&R.blockers.length===0&&R.checks_failed===0);
 add("846 executed current checks",R.checks_passed===846&&R.checks.length===846&&R.checks.every(x=>x.pass===true));
 add("760 plus86 independent components",R.check_components.independent_core===760&&R.check_components.independent_binding_final===86);
 add("actual binding/final identities",R.final_binding_commit==="ae1d609f9548b235b1df1182d3d05b61249c20fc"&&R.final_documentary_commit==="dbcc64807ebf145c57da2b823517496b1a768985");
 add("172 current plus3 historical versions",R.complete_current_versions===172&&R.historical_before_image_versions===3);
 add("60 measured accepted exclusions",R.accepted_exclusions===60);
 add("111 exact old grafts",R.original_grafts===111&&R.old_original_member_subtree==="62b1b5611cee8407d8cb129424e0f6cb4cfefdfc");
 add("no Lean/native acceptance implied",R.native_acceptance===false&&R.current_native_approval===false&&R.original196_status==="UNDECIDED");
 add("all reserved operations remain zero",Object.values(R.operations).every(x=>x===0));
 add("source and historical control authorship disclosed",R.independence.historical_contributions.includes("R126")&&R.independence.current_control_authorship.includes("Incoming")&&R.independence.ancestry_assistance.length>50);
 add("17 substantive findings and no candidate correction",R.findings.length===17&&R.findings.every(x=>x.result==="PASS"));
 add("488 author checks separate from current846",R.author_preparation_result.checks_passed===488&&R.author_preparation_result.checks_failed===0&&R.checks_passed===R.check_components.independent_core+R.check_components.independent_binding_final);
 for(const [role,p]of Object.entries(K.roles)){
  add("native "+role+" exact contract",eq(R[role],p));
  const h=H(C.files[p.path.slice(C.gate.length+1)]);add("native "+role+" actual complete bytes",R[role].bytes===h.bytes&&R[role].sha256===h.sha256&&R[role].git_blob===h.git_blob&&R[role].path===p.path);
 }
 return{schema:"p196-r126-thirteen-independent-report-contract-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks};
}
