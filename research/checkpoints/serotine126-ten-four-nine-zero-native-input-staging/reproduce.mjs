import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
const root=path.dirname(fileURLToPath(import.meta.url));
const read=n=>fs.readFileSync(path.join(root,n),"utf8");
const U=Function("return "+read("hash_text.js"))();
const H=s=>{const p=U.pin(s);return {bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob_sha1};};
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const manifest=JSON.parse(read("STAGED_INPUTS_MANIFEST.json"));
let text="";
for(const part of manifest.parts){const raw=read(part.file);if(!same(H(raw),{bytes:part.bytes,sha256:part.sha256,git_blob:part.git_blob}))throw Error("part pin "+part.file);text+=raw;}
if(!same(H(text),manifest.whole)||text.length!==manifest.characters)throw Error("whole serialized input");
const input=JSON.parse(text),check=Function("return "+read("check_staged_inputs.js"))();
const result=check(input,H),expected=JSON.parse(read("STAGED_CHECKS.json"));
if(!same(result,expected)||result.checks_failed!==0)throw Error("staged checks mismatch");
console.log(JSON.stringify({checks_passed:result.checks_passed,checks_failed:result.checks_failed,native_readiness:false,core_published:false}));
