import {readFileSync} from "node:fs";
const base=new URL("../",import.meta.url);
const read=p=>readFileSync(new URL(p,base),"utf8");
const D=Function(read("source_intake/streaming_digests.js")+";return makeStreamingDigests;")()();
const H=Function("D",read("source_intake/hash_text.js")+";return hashText;")(D);
const same=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
const m=JSON.parse(read("source_intake/INPUT_MANIFEST.json"));
let input="";
for(const p of m.parts){const b=read(p.path);if(!same(H(b),p))throw Error("input part "+p.path);input+=b;}
if(!same(H(input),m.input_pin))throw Error("whole input");
const build=Function(read("source_intake/build_sources.js")+";return buildFiveSourceIntake;")();
const R=build(JSON.parse(input),H);
for(const [p,b] of Object.entries(R.files))if(read(p)!==b)throw Error("output "+p);
console.log(JSON.stringify({status:"PASS",source_checks:R.checks.length,failures:0,generated_outputs:Object.keys(R.files).length,input_parts:m.parts.length}));
