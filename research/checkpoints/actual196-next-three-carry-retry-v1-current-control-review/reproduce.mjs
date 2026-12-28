export async function reproduce(readText) {
 const paths=["INPUTS_MANIFEST.json","COMBINED_REVIEW.json","check_control.cjs","check_report.cjs","hash_runtime.cjs","CHECKS.json","REPORT_CHECKS.json"];
 const texts=Object.fromEntries(await Promise.all(paths.map(async p=>[p,await readText(p)])));
 const hm={exports:{}},cm={exports:{}},rm={exports:{}};
 new Function("module",texts["hash_runtime.cjs"])(hm);
 new Function("module",texts["check_control.cjs"])(cm);
 new Function("module",texts["check_report.cjs"])(rm);
 const manifest=JSON.parse(texts["INPUTS_MANIFEST.json"]),cache=new Map(),H=t=>{if(!cache.has(t))cache.set(t,hm.exports.H(t));return cache.get(t);};
 const parts=await Promise.all(manifest.parts.map(async p=>{const s=await readText(p.path),h=H(s);if(["bytes","sha256","git_blob"].some(k=>h[k]!==p[k]))throw new Error("Input part mismatch "+p.path);return s;}));
 const whole=parts.join(""),pin=H(whole);
 if(["bytes","sha256","git_blob"].some(k=>pin[k]!==manifest.whole[k]))throw new Error("Complete input reconstruction mismatch");
 const input=JSON.parse(whole),report=JSON.parse(texts["COMBINED_REVIEW.json"]),current=cm.exports.run(input,H),contract=rm.exports.run(input,report);
 if(JSON.stringify(current)!==JSON.stringify(JSON.parse(texts["CHECKS.json"])))throw new Error("Current delta check result differs");
 if(JSON.stringify(contract)!==JSON.stringify(JSON.parse(texts["REPORT_CHECKS.json"])))throw new Error("Strict report result differs");
 if(current.failed||contract.failed)throw new Error("Current control review failed");
 return {status:"PASS",current_checks:current.passed,report_contract_checks:contract.passed,failed:0,complete_bodies:current.input_integrity.unique_complete_bodies,immutable_references:current.input_integrity.immutable_references,input_parts:parts.length,complete_input_bytes:pin.bytes,native_execution:false,old_synthetic_suite:false,old_control_suite:false};
}
