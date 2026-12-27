async function reproduceReceiverReview(readText) {
  const utility=await readText("evidence_utils.js");
  const U=Function(utility+";return makeEvidenceUtilities();")();
  const G=Function(utility+";return defsGitBlob;")();
  const H=t=>{const b=U.utf8encode(t);return {bytes:b.length,sha256:U.sha256(b),git_blob:G(b,U)};};
  const J=x=>JSON.stringify(x,null,2)+"\n";
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const require=(p,m)=>{if(!p)throw new Error(m);};
  const index=JSON.parse(await readText("INPUTS_INDEX.json"));
  let joined="";
  for(const part of index.parts){const body=await readText(part.path);require(same(H(body),part.pin),"Input part pin mismatch: "+part.path);joined+=body;}
  require(same(H(joined),index.joined_pin),"Joined input pin mismatch");
  const I=JSON.parse(joined), code=await readText("review_receiver.js");
  const result=Function(code+";return reviewReceiver;")()(I,H);
  require(J(result)===await readText("INDEPENDENT_CHECKS.json"),"Independent result differs");
  const report=JSON.parse(await readText("COMBINED_REVIEW.json"));
  const parent=JSON.parse(await readText("PARENT_REVIEW_BINDING.json"));
  const contractCode=await readText("check_report.js");
  const contract=Function(contractCode+";return checkReceiverReport;")()(report,I,result,parent,H);
  require(J(contract)===await readText("REPORT_CONTRACT_CHECKS.json"),"Report contract result differs");
  require(result.status==="PASS"&&contract.status==="PASS","A review check failed");
  return {schema:"p196-receiver-review-reproduction-v1",status:"PASS",source_commit:I.source_commit,input_parts:index.parts.length,input_pin:index.joined_pin,source_checks:result.checks_passed,report_contract_checks:contract.checks_passed,checks_failed:0,original_requests:0,binary_reads:0,python_executions:0,lean_processes:0,ref_mutations:0};
}
