function checkOneReport(R,C,H){
 const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const K=JSON.parse(C.documentary_reads.find(x=>x.name==="CONTROL_REVIEW_CONTRACT.json").content),core="a1a3d569d13c22b2861a0c7f23513ea7db8bcfb7";
 add("exact native report schema",R.schema===K.required_schema);
 add("exact native report status",R.status===K.required_status);
 add("actual reviewed source/control core",R.reviewed_commit===core&&R.source_snapshot===core&&K.reviewed_commit===core&&K.source_snapshot===core);
 add("one selected module",R.new_module_count===1&&R.ordered_modules.length===1);
 add("one full endpoint",R.new_endpoint_count===1&&same(R.endpoint_counts,[1]));
 add("three native stages",R.new_native_stages===3);
 add("six old imports",R.old_module_count===6);
 add("exact ONE descriptor",R.target_descriptor_sha256==="a9c4d3d2ea33d081542221a7f293b561ed6bb0fde96407afedde2c91c7ce3e05");
 add("genuine source review preserved",R.source_api_reviews_preserved===true);
 add("selected source/audit copies unchanged",R.source_audit_changed===false);
 add("zero blockers and failures",R.blockers.length===0&&R.checks_failed===0);
 add("513 independent current checks",R.checks_passed===513&&R.checks.length===513&&R.checks.every(x=>x.pass===true));
 add("455 core plus58 documentary separately attributed",R.check_components.independent_core===455&&R.check_components.independent_binding_final===58);
 add("actual binding/final",R.final_binding_commit==="e56b7c67376044c7fab93ea6087c87236eb07b0c"&&R.final_documentary_commit==="b09b2b9debf9fbc476371a993c2403e8a44c58ac");
 add("131 current versions plus3 historical before-images",R.complete_current_versions===131&&R.historical_before_image_versions===3);
 add("72 unique measured exclusions",R.accepted_exclusions===72&&R.accepted_exclusion_modules.length===72&&new Set(R.accepted_exclusion_modules).size===72);
 add("111 original grafts and exact subtree",R.original_grafts===111&&R.old_original_member_subtree==="62b1b5611cee8407d8cb129424e0f6cb4cfefdfc");
 add("no native success or activation claim",R.native_acceptance===false&&R.current_native_approval===false&&R.original196_status==="UNDECIDED");
 add("all reserved operations zero",Object.values(R.operations).every(x=>x===0));
 add("historical/source reviewer versus current preparer disclosed",R.independence.historical_contributions.includes("R126")&&R.independence.current_control_authorship.includes("Incoming")&&R.independence.current_source_review.includes("86e4291")&&R.independence.ancestry_assistance.length>50);
 add("17 substantive findings without source correction",R.findings.length===17&&R.findings.every(x=>x.result==="PASS"));
 add("172 author checks remain separate",R.author_preparation_result.checks_passed===172&&R.author_preparation_result.checks_failed===0&&R.author_preparation_result.generated_files===56&&R.checks_passed===R.check_components.independent_core+R.check_components.independent_binding_final);
 for(const[role,z]of Object.entries(K.roles)){add("native role exactly matches contract "+role,same(R[role],z));const h=H(C.files[z.path.slice(C.gate.length+1)]);add("native role complete body pin "+role,R[role].path===z.path&&R[role].bytes===h.bytes&&R[role].sha256===h.sha256&&R[role].git_blob===h.git_blob);}
 return{schema:"p196-r126-one-four-even-report-contract-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks};
}
