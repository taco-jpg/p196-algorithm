export function reproduce(files) {
  const manifest=JSON.parse(files["INPUTS.json"]);
  const hm={exports:{}};new Function("module",files["hash_runtime.cjs"])(hm);const H=hm.exports.H;
  const checks=[],records=[];const check=(id,ok)=>checks.push({id,ok:!!ok});
  for(const part of manifest.parts){
    const text=files[part.path];if(typeof text!=="string")throw Error("Missing part "+part.path);
    const p=H(text);check("part:"+part.path,p.bytes===part.bytes&&p.sha256===part.sha256&&p.git_blob===part.git_blob);
    records.push(...JSON.parse(text).records);
  }
  check("reference-count-and-bytes",records.length===manifest.reference_count&&records.reduce((n,r)=>n+r.bytes,0)===manifest.reference_bytes);
  const c=H(files["check_source.cjs"]),h=H(files["hash_runtime.cjs"]);
  check("checker-pin",c.bytes===manifest.checker_pin.bytes&&c.sha256===manifest.checker_pin.sha256&&c.git_blob===manifest.checker_pin.git_blob);
  check("hash-helper-pin",h.bytes===manifest.hash_helper_origin.bytes&&h.sha256===manifest.hash_helper_origin.sha256&&h.git_blob===manifest.hash_helper_origin.git_blob);
  if(checks.some(c=>!c.ok))throw Error("Input packaging check failed");
  const cm={exports:{}};new Function("module",files["check_source.cjs"])(cm);
  const result=cm.exports.run(records,H);
  return {schema:"p196-returned-author-reproduction-v1",source_api:result,transport_checks:checks,passed:result.passed+checks.filter(c=>c.ok).length,failed:result.failed+checks.filter(c=>!c.ok).length,native_acceptance:false,lean_executed:false,scalar_diagnostics_replayed:false};
}
