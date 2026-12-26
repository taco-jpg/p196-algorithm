import { readFileSync } from "node:fs";
import { createHash } from "node:crypto";
const text=p=>readFileSync(new URL("../"+p,import.meta.url),"utf8");
const H=s=>{const b=Buffer.from(s,"utf8");return{bytes:b.length,sha256:createHash("sha256").update(b).digest("hex"),git_blob:createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length+String.fromCharCode(0),"utf8"),b])).digest("hex")};};
const index=JSON.parse(text("preparation/EXPECTED_INPUTS_INDEX.json"));
let full="";
for(const p of index.parts){const s=text(p.path);if(JSON.stringify(H(s))!==JSON.stringify({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}))throw Error("Part identity "+p.path);full+=s;}
if(JSON.stringify(H(full))!==JSON.stringify(index.whole))throw Error("Whole input identity");
const {inputs,config}=JSON.parse(full),U=Function("return "+text("evidence_utilities.js"))()(),derive=Function("return "+text("derive_expected.js"))();
const result=derive(inputs,config,H,U),expected=JSON.stringify(result.expected,null,2)+"\n";
if(result.checks_failed||expected!==text("EXPECTED.json"))throw Error("Saved-text derivation mismatch");
process.stdout.write(JSON.stringify({checks_passed:result.checks_passed,checks_failed:result.checks_failed,expected:H(expected),operations:result.operations})+"\n");
