export function reproduce(files) {
  const moduleFrom = name => { const m={exports:{}}; new Function("module",files[name])(m); return m.exports; };
  const {H}=moduleFrom("hash_runtime.cjs");
  const I=JSON.parse(files["INPUTS.json"]),R=JSON.parse(files["CONTROL_REVIEW.json"]);
  const current=moduleFrom("check_control.cjs").run(I,H);
  const report=moduleFrom("check_report.cjs").runReport(I,H,R,current);
  if(current.checks_failed||report.checks_failed) throw Error(JSON.stringify({current:current.checks.filter(x=>!x.pass),report:report.checks.filter(x=>!x.pass)}));
  const expected=JSON.parse(files["CHECKS.json"]);
  if(JSON.stringify(current)!==JSON.stringify(expected)) throw Error("Current result differs from saved whole result");
  return {status:"PASS",source_checks:current.checks_passed,report_checks:report.checks_passed,checks_failed:0,complete_references:I.references.length,complete_reference_bytes:I.references.reduce((s,r)=>s+r.bytes,0),original_parser_invocations:0,archive_requests:0,native_processes:0,receiver_executions:0};
}
// CLI_ONLY
if (typeof process !== "undefined" && process.argv[1] && import.meta.url === new URL(process.argv[1],"file:").href) {
  const {readFile}=await import("node:fs/promises");
  const names=["hash_runtime.cjs","INPUTS.json","CONTROL_REVIEW.json","check_control.cjs","check_report.cjs","CHECKS.json"];
  const files=Object.fromEntries(await Promise.all(names.map(async n=>[n,await readFile(new URL(n,import.meta.url),"utf8")])));
  console.log(JSON.stringify(reproduce(files),null,2));
}
