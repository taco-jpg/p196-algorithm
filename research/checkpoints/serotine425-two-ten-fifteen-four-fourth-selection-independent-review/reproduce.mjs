export async function reproduce(readLocal) {
  const input=JSON.parse(await readLocal("INPUTS.json"));
  const hm={exports:{}};
  new Function("module",await readLocal("hash_runtime.cjs"))(hm);
  const H=hm.exports.H;
  for(const r of input.references) {
    const actual=H(r.content);
    for(const k of ["bytes","sha256","git_blob"]) if(actual[k]!==r.hash[k]) throw Error("Whole ordinary input pin: "+r.key);
    if(r.complete!==true) throw Error("Incomplete ordinary input: "+r.key);
  }
  const cm={exports:{}};
  new Function("module",await readLocal("check_source.cjs"))(cm);
  const current=cm.exports.run(input,H);
  const report=JSON.parse(await readLocal("COMBINED_REVIEW.json"));
  const contract=cm.exports.checkReport(report,input,H,current);
  if(current.checks_failed||contract.checks_failed) throw Error(JSON.stringify({current,contract}));
  if(JSON.stringify(current)!==JSON.stringify(JSON.parse(await readLocal("CHECKS.json")))) throw Error("Current source result differs");
  if(JSON.stringify(contract)!==JSON.stringify(JSON.parse(await readLocal("REPORT_CONTRACT_CHECKS.json")))) throw Error("Current contract result differs");
  return {schema:"p196-fourth-selection-returned-independent-reproduction-v1",status:"PASS",
    source_checks_passed:current.checks_passed,report_contract_checks_passed:contract.checks_passed,
    checks_passed:current.checks_passed+contract.checks_passed,checks_failed:0,
    complete_reference_count:input.references.length,complete_reference_bytes:input.references.reduce((n,r)=>n+r.hash.bytes,0),
    author_suite_replayed:false,prior_genuine_suites_replayed:0,old_scalar_suites_replayed:0,
    native_processes:0,original_requests:0,parser_invocations:0,archive_requests:0,opaque_reads:0,ref_mutations:0};
}
