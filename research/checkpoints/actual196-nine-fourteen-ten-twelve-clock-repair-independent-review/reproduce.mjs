export function reproduce(files){
 const h={exports:{}},s={exports:{}},c={exports:{}};
 new Function("module",files["hash_runtime.cjs"])(h);
 new Function("module",files["check_source.cjs"])(s);
 new Function("module",files["check_contract.cjs"])(c);
 const input=JSON.parse(files["INPUTS.json"]),report=JSON.parse(files["COMBINED_REVIEW.json"]);
 const source=s.exports.run(input,h.exports.H),contract=c.exports.run(report,input,s.exports.extract,h.exports.H);
 return {source,contract,passed:source.passed+contract.passed,failed:source.failed+contract.failed,native_acceptance:false};
}
// CLI_ONLY
import fs from "node:fs";
import path from "node:path";
const root=path.dirname(new URL(import.meta.url).pathname);
const names=["hash_runtime.cjs","check_source.cjs","check_contract.cjs","INPUTS.json","COMBINED_REVIEW.json"];
console.log(JSON.stringify(reproduce(Object.fromEntries(names.map(n=>[n,fs.readFileSync(path.join(root,n),"utf8")]))),null,2));
