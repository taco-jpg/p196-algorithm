export function reproduce(files){
const hm={exports:{}};new Function("module",files["hash_runtime.cjs"])(hm);const H=hm.exports.H,manifest=JSON.parse(files["INPUTS.json"]),records=[],checks=[];
const same=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob,C=(id,ok)=>checks.push({id,ok:!!ok});
for(const p of manifest.parts){C("part:"+p.path,same(H(files[p.path]),p));records.push(...JSON.parse(files[p.path]).records);}
C("reference-count-and-bytes",records.length===manifest.reference_count&&records.reduce((n,r)=>n+r.bytes,0)===manifest.reference_bytes);
C("checker",same(H(files["check_interfaces.cjs"]),manifest.checker_pin));C("hash-helper",same(H(files["hash_runtime.cjs"]),manifest.hash_helper));
for(const [name,p] of Object.entries(manifest.artifact_pins))C("artifact:"+name,same(H(files[name]),p));
if(checks.some(x=>!x.ok))throw Error("Input or artifact binding failed");
const cm={exports:{}};new Function("module",files["check_interfaces.cjs"])(cm);
const result=cm.exports.run(records,H,JSON.parse(files["SUPPLIER_INTERFACES.json"]),JSON.parse(files["SUPPLIER_HANDOFF.json"]),JSON.parse(files["NATIVE_STATUS.json"]),JSON.parse(files["COMPATIBILITY_OBSERVATIONS.json"]));
return {schema:"p196-recovered-interface-returned-reproduction-v1",interface_checks:result,packaging_checks:checks,passed:result.passed+checks.filter(x=>x.ok).length,failed:result.failed+checks.filter(x=>!x.ok).length,native_executed:false,whole_module_genuine:false};
}
