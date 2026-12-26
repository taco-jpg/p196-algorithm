import fs from "node:fs";
import path from "node:path";
import assert from "node:assert/strict";
import {fileURLToPath} from "node:url";
const here=path.dirname(fileURLToPath(import.meta.url)),root=path.dirname(here);
const read=p=>fs.readFileSync(path.join(root,p),"utf8"),fn=p=>(0,eval)("("+read(p).trim()+")");
const U=fn("preparation/three_ten_decide_digests.js");
const H=s=>{const p=U.pin(s);return{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob_sha1};};
const manifest=JSON.parse(read("preparation/THREE_TEN_DECIDE_RETRY_INPUTS_MANIFEST.json"));
let raw="";for(const p of manifest.parts){const t=read(p.path);assert.deepEqual(H(t),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});raw+=t;}
assert.deepEqual(H(raw),manifest.whole);
const B=fn("preparation/build_three_ten_decide_retry.js")(JSON.parse(raw),H,fn("preparation/python_regions.js"));
const pins=JSON.parse(read("preparation/GENERATED_FILE_PINS.json"));
for(const [p,t]of Object.entries(B.files)){assert.deepEqual(H(t),pins[p]);}
const finalDeltaPath=path.join(root,"FINAL_BINDING_DELTA.json");
const finalDelta=fs.existsSync(finalDeltaPath)?JSON.parse(fs.readFileSync(finalDeltaPath,"utf8")):null;
for(const [p,t]of Object.entries(B.files)){const frame=finalDelta?.frames?.find(x=>x.path===p||x.path.endsWith("/"+p));const actual=read(p);assert.equal(actual,frame?frame.after:t);if(frame)assert.equal(frame.before,t);}
const checks=JSON.parse(read("AUTHOR_CHECKS.json"));assert.deepEqual(B.checks,checks.checks);assert.equal(B.checks.every(x=>x.pass),true);
console.log(JSON.stringify({status:"PASS",checks:B.checks.length,files:Object.keys(B.files).length,native_actions:0,original_requests:0,ref_actions:0}));
