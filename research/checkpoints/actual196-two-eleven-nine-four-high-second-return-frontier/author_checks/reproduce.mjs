export function reproduce(files) {
  const manifest=JSON.parse(files["INPUTS.json"]);
  function loaded(name){const m={exports:{}};new Function("module",files[name])(m);return m.exports;}
  const hash=loaded("hash_runtime.cjs"),interfaces=loaded("interface_runtime.cjs"),checker=loaded("check_source.cjs");
  const programChecks=Object.entries(manifest.programs).map(([name,pin])=>{const p=hash.H(files[name]);return{id:"program:"+name,ok:p.bytes===pin.bytes&&p.sha256===pin.sha256&&p.git_blob===pin.git_blob};});
  const source=checker.checkSource(manifest.references,{H:hash.H,...interfaces});
  return {schema:"p196-low-terminal-high-second-attachment-author-reproduction-v1",source,program_checks:programChecks,passed:source.passed+programChecks.filter(x=>x.ok).length,failed:source.failed+programChecks.filter(x=>!x.ok).length,lean_executed:false,scalar_census_executed:false,old_suite_replayed:false,native_acceptance:false};
}
