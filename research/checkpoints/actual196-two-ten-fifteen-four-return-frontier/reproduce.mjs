export function reproduce(files){
 const h={exports:{}},c={exports:{}};
 new Function("module",files["hash_runtime.js"])(h);
 new Function("module",files["check_source.js"])(c);
 return c.exports.run(JSON.parse(files["AUTHOR_INPUTS.json"]),h.exports.H);
}
// CLI_ONLY
import fs from "node:fs";
import path from "node:path";
const root=path.dirname(new URL(import.meta.url).pathname);
const files=Object.fromEntries(["hash_runtime.js","check_source.js","AUTHOR_INPUTS.json"].map(p=>[p,fs.readFileSync(path.join(root,p),"utf8")]));
console.log(JSON.stringify(reproduce(files),null,2));
