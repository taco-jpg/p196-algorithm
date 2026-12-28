export async function reproduce(readText) {
  const loadCjs = text => { const module = {exports:{}}; new Function("module",text)(module); return module.exports; };
  const H = loadCjs(await readText("hash_runtime.cjs")).H;
  const manifest = JSON.parse(await readText("INPUTS_MANIFEST.json"));
  let raw = "";
  for (const part of manifest.parts) {
    const text = await readText(part.path), h = H(text);
    if (!["bytes","sha256","git_blob"].every(k=>h[k]===part[k])) throw Error("Complete input part mismatch: "+part.path);
    raw += text;
  }
  if (!["bytes","sha256","git_blob"].every(k=>H(raw)[k]===manifest.whole_input[k])) throw Error("Complete input reconstruction mismatch");
  const input = JSON.parse(raw);
  const checker = loadCjs(await readText("check_source.cjs"));
  const current = checker.run(input,H);
  const report = JSON.parse(await readText("COMBINED_REVIEW.json"));
  const contract = checker.checkReport(report,input,H,current);
  if (!checker.same(current,JSON.parse(await readText("CHECKS.json")))) throw Error("Saved current checks differ");
  if (!checker.same(contract,JSON.parse(await readText("REPORT_CONTRACT_CHECKS.json")))) throw Error("Saved report checks differ");
  return {
    schema:"p196-ten-thirteen-twelve-eighteen-returned-reproduction-v1",
    status:current.checks_failed+contract.checks_failed===0?"PASS":"FAIL",
    checks_passed:current.checks_passed+contract.checks_passed,
    checks_failed:current.checks_failed+contract.checks_failed,
    source_checks:current.checks_passed,
    report_contract_checks:contract.checks_passed,
    complete_input:manifest.whole_input,
    complete_references:input.references.length,
    complete_reference_bytes:input.references.reduce((n,r)=>n+r.hash.bytes,0),
    input_parts_verified:manifest.parts.length,
    input_parts_counted_as_mathematical_checks:false,
    native_processes:0,
    original_requests:0,
    scalar_enumerations:0,
    author_checker_executions:0,
    current,contract
  };
}
if (typeof process !== "undefined" && process.argv?.[1]?.endsWith("reproduce.mjs")) {
  const fs = await import("node:fs/promises");
  const path = await import("node:path");
  const root = path.dirname(process.argv[1]);
  const result = await reproduce(name=>fs.readFile(path.join(root,name),"utf8"));
  console.log(JSON.stringify(result,null,2));
  if (result.checks_failed) process.exitCode=1;
}
