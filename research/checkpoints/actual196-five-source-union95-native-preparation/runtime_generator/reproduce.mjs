import {readFileSync} from "node:fs";
const base=new URL("../",import.meta.url);
const read=p=>readFileSync(new URL(p,base),"utf8");
const D=Function(read("runtime_generator/streaming_digests.js")+";return makeStreamingDigests;")()();
const H=Function("D",read("runtime_generator/hash_text.js")+";return hashText;")(D);
const same=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
const m=JSON.parse(read("runtime_generator/INPUT_MANIFEST.json"));
let input="";
for(const p of m.parts){const b=read(p.path);if(!same(H(b),p))throw Error("input part "+p.path);input+=b;}
if(!same(H(input),m.input_pin))throw Error("whole input");
const generate=Function(read("runtime_generator/build_runtime.js")+";return generateFive95Runtime;")();
const check=Function(read("runtime_generator/check_runtime.js")+";return checkFive95Runtime;")();
const I=JSON.parse(input),O=generate(I,H),R=check(I,O,H);
if(R.checks_failed||JSON.stringify(R,null,2)+"\n"!==read("runtime_generator/AUTHOR_CHECKS.json"))throw Error("current runtime draft checks");
for(const p of ["prepare_five_union95_gate.py","git_origin_cache.py","research-serotine95-five-source-union95.yml.txt"])
 if(read("runtime_generator/draft/"+p)!==O.files[p])throw Error("draft output "+p);
if(JSON.stringify(JSON.parse(read("runtime_generator/CONTROL_DELTA.json")).frames)!==JSON.stringify(O.frames))throw Error("delta frames");
console.log(JSON.stringify({status:"PASS",runtime_draft_checks:R.checks_passed,failures:0,generated_programs:3,reversible_frames:O.frames.length,input_parts:m.parts.length,received174_ready:false}));
