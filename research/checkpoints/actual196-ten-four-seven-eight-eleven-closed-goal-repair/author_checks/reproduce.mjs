export function reproduce(files) {
  const hm = {exports:{}};
  new Function("module", files["hash_runtime.cjs"])(hm);
  const H = hm.exports.H;
  const manifest = JSON.parse(files["INPUTS.json"]);
  const records = [];
  const transportChecks = [];
  const same = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  for (const part of manifest.parts) {
    const text = files[part.path];
    const pin = H(text);
    transportChecks.push({id:"part:"+part.path,ok:same(pin,{bytes:part.bytes,sha256:part.sha256,git_blob:part.git_blob})});
    records.push(...JSON.parse(text).records);
  }
  transportChecks.push({id:"reference-count-and-bytes",ok:records.length===manifest.reference_count && records.reduce((n,r)=>n+r.pin.bytes,0)===manifest.reference_bytes});
  transportChecks.push({id:"checker-pin",ok:same(H(files["check_source.cjs"]),manifest.checker_pin)});
  const hh = manifest.hash_helper_origin;
  transportChecks.push({id:"hash-helper-pin",ok:same(H(files["hash_runtime.cjs"]),{bytes:hh.bytes,sha256:hh.sha256,git_blob:hh.git_blob})});
  const cm = {exports:{}};
  new Function("module", files["check_source.cjs"])(cm);
  const current = cm.exports.run(records,H);
  return {schema:"p196-returned-author-reproduction-v1",source_api:current,transport_checks:transportChecks,passed:current.passed+transportChecks.filter(x=>x.ok).length,failed:current.failed+transportChecks.filter(x=>!x.ok).length,native_acceptance:false,lean_executed:false,scalar_diagnostics_replayed:false};
}
