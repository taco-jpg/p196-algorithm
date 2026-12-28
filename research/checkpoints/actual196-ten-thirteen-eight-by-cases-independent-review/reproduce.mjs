export async function reproduce(read) {
 const manifest=JSON.parse(await read("INPUTS.json"));
 const hash={exports:{}};new Function("module",await read("hash_runtime.cjs"))(hash);
 const H=hash.exports.H,records=[],partChecks=[];
 for(const part of manifest.parts){
  const text=await read(part.path),pin=H(text);
  const ok=["bytes","sha256","git_blob"].every(k=>pin[k]===part[k]);
  partChecks.push({path:part.path,pass:ok});
  if(!ok)throw Error("Input part pin mismatch: "+part.path);
  const value=JSON.parse(text);
  if(JSON.stringify(value.records.map(r=>r.name))!==JSON.stringify(part.records))throw Error("Part record inventory");
  records.push(...value.records);
 }
 const metadata=records.map(({content,...r})=>r);
 if(JSON.stringify(metadata)!==JSON.stringify(manifest.references))throw Error("Complete input references");
 const input={...manifest.input_header,records},checker={exports:{}},helpers={exports:{}};
 new Function("module",await read("source_helpers.cjs"))(helpers);
 new Function("module","require",await read("check_source.cjs"))(checker,name=>{
  if(name==="./hash_runtime.cjs")return hash.exports;if(name==="./source_helpers.cjs")return helpers.exports;throw Error("Unexpected module: "+name);
 });
 const source=checker.exports.run(input);
 const report=JSON.parse(await read("COMBINED_REVIEW.json"));
 const contract=checker.exports.reportContract(report,input);
 return {schema:"p196-v1-task30-by-cases-returned-reproduction-v1",
  source_checks_passed:source.checks_passed,source_checks_failed:source.checks_failed,
  contract_checks_passed:contract.checks_passed,contract_checks_failed:contract.checks_failed,
  complete_references:records.length,complete_input_bytes:records.reduce((n,r)=>n+r.pin.bytes,0),
  part_checks:partChecks,failures:[...source.checks,...contract.checks].filter(x=>!x.pass),
  native_acceptance:false,lean_invocations:0,original_reads:0,parser_invocations:0};
}
