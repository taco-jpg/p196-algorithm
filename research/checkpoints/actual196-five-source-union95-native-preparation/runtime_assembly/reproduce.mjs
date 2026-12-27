import {readFileSync} from "node:fs";
const base=new URL("../",import.meta.url),read=p=>readFileSync(new URL(p,base),"utf8");
const D=Function(read("runtime_assembly/streaming_digests.js")+";return makeStreamingDigests;")()();
const H=Function("D",read("runtime_assembly/hash_text.js")+";return hashText;")(D);
const same=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
const manifest=JSON.parse(read("runtime_assembly/INPUT_MANIFEST.json"));
let input="";for(const p of manifest.parts){const text=read(p.path);if(!same(H(text),p))throw Error("input part "+p.path);input+=text;}
if(!same(H(input),manifest.input_pin))throw Error("whole input");
const I=JSON.parse(input),generate=Function(read("runtime_assembly/build_runtime.js")+";return generateFive95Runtime;")();
const check=Function(read("runtime_assembly/check_runtime.js")+";return checkFive95Runtime;")();
const pack=Function(read("runtime_assembly/package_runtime.js")+";return packageFive95Runtime;")();
const O=generate(I,H),P=pack(I,O,H,check);
for(const [p,text]of Object.entries(P.files))if(read(p)!==text)throw Error("generated current file "+p);
if(P.checks.checks_failed)throw Error("current checks");
console.log(JSON.stringify({status:"PASS",current_runtime_checks:P.checks.checks_passed,failures:0,generated_outputs:Object.keys(P.files).length,reversible_frames:O.frames.length,roles:Object.keys(P.roles).length,input_parts:manifest.parts.length,received174_ready:true}));
