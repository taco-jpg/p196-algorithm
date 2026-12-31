#!/usr/bin/env node
// Reproduce the narrow selected-source join. The full original review is bound by its exact result.
import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
const root=process.argv[2]||process.cwd();
const pin=x=>{const b=Buffer.isBuffer(x)?x:Buffer.from(x,"utf8");return{bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),blob:crypto.createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length+String.fromCharCode(0)),b])).digest("hex")};};
const inputs=fs.readFileSync(path.join(root,"selected_inputs.json"),"utf8"),code=fs.readFileSync(path.join(root,"review_selected.mjs"),"utf8");
if(JSON.stringify(pin(inputs))!==JSON.stringify({"bytes":714297,"sha256":"d21591197b44d8c83a01087a0728cde907fde062331254fe09983fde69ffaaa6","blob":"57c1f8955ceefe3b9f2945fa18bf1697e86472a7"}))throw Error("selected input pin");
if(JSON.stringify(pin(code))!==JSON.stringify({"bytes":5481,"sha256":"5ae0fc3adc32b1f0824a12455c0d347fa9b54d1970ae3cd751714c43c367b3be","blob":"c49bf11db022436278bc6acda959aec10950f0bb"}))throw Error("selected checker pin");
const result=new Function(code+";return reviewSelectedNormalization;")()(JSON.parse(inputs),pin);
fs.writeFileSync(path.join(root,"selected_rerun.json"),JSON.stringify(result,null,2)+"\n");
console.log(JSON.stringify(result.summary));
