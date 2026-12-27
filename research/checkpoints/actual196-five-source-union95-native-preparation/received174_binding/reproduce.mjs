import {readFileSync} from "node:fs";
const base=new URL("../",import.meta.url),read=p=>readFileSync(new URL(p,base),"utf8");
const D=Function(read("received174_binding/streaming_digests.js")+";return makeStreamingDigests;")()();
const H=Function("D",read("received174_binding/hash_text.js")+";return hashText;")(D);
const same=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
const manifest=JSON.parse(read("received174_binding/INPUT_MANIFEST.json"));
let input="";for(const p of manifest.parts){const s=read(p.path);if(!same(H(s),p))throw Error(p.path);input+=s;}
if(!same(H(input),manifest.input_pin))throw Error("whole input");
const bind=Function(read("received174_binding/build_received174.js")+";return buildReceived174Bindings;")();
const build=Function(read("received174_binding/build_data.js")+";return buildFive95ReceivedData;")();
const R=build(JSON.parse(input),H,bind);
for(const [p,s]of Object.entries(R.files))if(read(p)!==s)throw Error("output "+p);
console.log(JSON.stringify({status:"PASS",data_checks:R.checks.length,failures:0,generated_outputs:Object.keys(R.files).length,input_parts:manifest.parts.length,actual_received174_bound:true,opaque_payload_reads:0}));
