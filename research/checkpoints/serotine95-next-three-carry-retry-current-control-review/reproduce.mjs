import fs from "node:fs";
import {createRequire} from "node:module";
const require=createRequire(import.meta.url);
const {H}=require("./hash_runtime.cjs");
const {reviewRetry}=require("./check_current.cjs");
const m=JSON.parse(fs.readFileSync(new URL("./INPUT_MANIFEST.json",import.meta.url),"utf8"));
let s="";for(const p of m.parts){const t=fs.readFileSync(new URL(p.path,import.meta.url),"utf8");if(JSON.stringify(H(t))!==JSON.stringify({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}))throw Error(p.path);s+=t;}
if(JSON.stringify(H(s))!==JSON.stringify(m.whole))throw Error("assembled input");
const result=reviewRetry(JSON.parse(s),H);process.stdout.write(JSON.stringify(result,null,2)+"\n");if(result.checks_failed)process.exitCode=1;
