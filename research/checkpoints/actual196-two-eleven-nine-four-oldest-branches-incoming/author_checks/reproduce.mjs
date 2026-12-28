export function reproduce(files) {
  const read=name=>{if(typeof files[name]!=="string")throw Error("Missing complete file "+name);return files[name];};
  const loadCjs=name=>{const m={exports:{}};new Function("module",read(name))(m);return m.exports;};
  const {H}=loadCjs("hash_runtime.cjs");
  const helper=loadCjs("interface_runtime.cjs"),checker=loadCjs("check_source.cjs");
  const manifest=JSON.parse(read("INPUTS.json")),expected=JSON.parse(read("CHECKS.json"));
  const result=checker.checkSource(manifest.references,{H,...helper});
  const extra=[];
  const ck=(id,ok)=>extra.push({id,ok:!!ok});
  ck("manifest-reference-count-bytes",manifest.reference_count===manifest.references.length&&manifest.reference_bytes===manifest.references.reduce((n,r)=>n+r.bytes,0));
  for(const [path,pin] of Object.entries(manifest.programs))ck("program-pin:"+path,JSON.stringify(H(read(path)))===JSON.stringify(pin));
  ck("exact-returned-author-result",JSON.stringify(result)===JSON.stringify(expected));
  const failed=extra.filter(x=>!x.ok);
  return {status:result.checks_failed+failed.length?"FAIL":"SOURCE_AUTHOR_PASS_NATIVE_PENDING",source_checks:result.checks_passed,source_failed:result.checks_failed,reproduction_checks:extra.length-failed.length,reproduction_failed:failed.length,checks_passed:result.checks_passed+extra.length-failed.length,checks_failed:result.checks_failed+failed.length,input_count:manifest.reference_count,input_bytes:manifest.reference_bytes,extra,native_executed:false};
}
