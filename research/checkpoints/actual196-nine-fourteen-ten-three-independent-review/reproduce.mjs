export async function reproduce(readText) {
  const loadCjs=async path=>{const m={exports:{}};new Function("module",await readText(path))(m);return m.exports;};
  const H=(await loadCjs("hash_runtime.cjs")).H;
  const inputs=JSON.parse(await readText("INPUTS.json"));
  const current=(await loadCjs("check_source.cjs")).run(inputs,H);
  const report=JSON.parse(await readText("COMBINED_REVIEW.json"));
  const contract=(await loadCjs("check_report.cjs")).run(report,inputs,current,H);
  const expected=JSON.parse(await readText("CHECKS.json"));
  const expectedContract=JSON.parse(await readText("REPORT_CHECKS.json"));
  if(JSON.stringify(current)!==JSON.stringify(expected))throw Error("Complete returned current checks differ");
  if(JSON.stringify(contract)!==JSON.stringify(expectedContract))throw Error("Complete returned report checks differ");
  if(current.failed||contract.failed)throw Error("Current source/report check failed");
  return {status:"PASS",source_checks:current.passed,report_checks:contract.passed,failures:0,
    ordinary_references:inputs.references.length,
    ordinary_body_bytes:inputs.references.reduce((n,r)=>n+r.hash.bytes,0),
    source_commit:inputs.source_commit,author_final:inputs.author_final,
    native_acceptance:false,author_suite_executions:0,scalar_census_executions:0,
    original_requests:0,native_executions:0};
}
