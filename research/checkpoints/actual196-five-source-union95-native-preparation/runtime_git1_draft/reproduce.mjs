import {readFileSync} from "node:fs";
const root=new URL("../",import.meta.url);
const read=p=>readFileSync(new URL(p,root),"utf8");
const D=Function(read("runtime_git1_draft/streaming_digests.js")+";return makeStreamingDigests;")()();
const H=Function("D",read("runtime_git1_draft/hash_text.js")+";return hashText;")(D);
const same=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
const M=JSON.parse(read("runtime_git1_draft/INPUT_MANIFEST.json"));
let joined="";for(const p of M.parts){const s=read(p.path);if(!same(H(s),p))throw Error(p.path);joined+=s;}
if(!same(H(joined),M.input_pin))throw Error("complete input");
const I=JSON.parse(joined),build=Function(read("runtime_git1_draft/build_received174.js")+";return buildReceived174Bindings;")();
const R=build(I,null,H);
for(const [p,s]of Object.entries(R.files))if(read(p)!==s)throw Error("output "+p);
const check=Function(read("runtime_git1_draft/check_draft.js")+";return checkGit1Draft;")();
const result=check(I,R,H);
if(JSON.stringify(result,null,2)+"\n"!==read("runtime_git1_draft/AUTHOR_CHECKS.json"))throw Error("check output");
console.log(JSON.stringify({status:result.status,checks:result.checks_passed,failed:result.checks_failed,actual_receiver_bound:R.bound_plan,input_parts:M.parts.length}));
