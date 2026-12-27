import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
const dir=path.dirname(fileURLToPath(import.meta.url));
const read=name=>fs.readFileSync(path.join(dir,name),"utf8");
const runtime=read("hash_runtime.js"),H=new Function(runtime+";return H;")();
const manifest=JSON.parse(read("INDEPENDENT_INPUTS_MANIFEST.json"));
const same=(x,y)=>x.bytes===y.bytes&&x.sha256===y.sha256&&x.git_blob===y.git_blob;
if(!same(H(runtime),manifest.hash_runtime))throw Error("runtime identity");
let input="";
for(const p of manifest.parts){const s=read(p.path);if(!same(H(s),p))throw Error("input part "+p.path);input+=s;}
if(!same(H(input),manifest.packed))throw Error("complete input identity");
const code=read("check_review.js");
if(!same(H(code),manifest.checker))throw Error("checker identity");
const result=new Function(code+";return review;")()(JSON.parse(input),H);
if(result.checks_failed)throw Error(JSON.stringify(result.failed));
process.stdout.write(JSON.stringify(result,null,2)+"\n");
