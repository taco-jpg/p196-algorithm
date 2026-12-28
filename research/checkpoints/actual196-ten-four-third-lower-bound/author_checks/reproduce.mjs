export function reproduce(files) {
  const moduleFrom = name => { const m={exports:{}}; new Function("module",files[name])(m); return m.exports; };
  const {H}=moduleFrom("hash_runtime.cjs");
  const I=JSON.parse(files["INPUTS.json"]);
  const result=moduleFrom("check_source.cjs").run(I,H);
  const saved=JSON.parse(files["CHECKS.json"]);
  if(result.checks_failed) throw Error(JSON.stringify(result.checks.filter(c=>!c.pass)));
  if(JSON.stringify(result)!==JSON.stringify(saved)) throw Error("Whole current author result differs");
  return {status:"PASS",author_checks:result.checks_passed,checks_failed:0,complete_references:I.references.length,complete_reference_bytes:I.references.reduce((s,r)=>s+r.hash.bytes,0),lean_invocations:0,native_processes:0,old_suites_replayed:0,scalar_census_runs:0};
}
// CLI_ONLY
if (typeof process !== "undefined" && process.argv[1] && import.meta.url === new URL(process.argv[1],"file:").href) {
  const {readFile}=await import("node:fs/promises");
  const names=["hash_runtime.cjs","INPUTS.json","check_source.cjs","CHECKS.json"];
  const files=Object.fromEntries(await Promise.all(names.map(async n=>[n,await readFile(new URL(n,import.meta.url),"utf8")])));
  console.log(JSON.stringify(reproduce(files),null,2));
}
