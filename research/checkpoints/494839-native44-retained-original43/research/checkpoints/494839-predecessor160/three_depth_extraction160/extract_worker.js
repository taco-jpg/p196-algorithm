"use strict";
const fs=require("fs"),crypto=require("crypto"),path=require("path");
const bpath=process.argv[2],b=JSON.parse(fs.readFileSync(bpath,"utf8"));
function pin(raw){return{git_blob:crypto.createHash("sha1").update(Buffer.from("blob "+raw.length+"\0")).update(raw).digest("hex"),bytes:raw.length,sha256:crypto.createHash("sha256").update(raw).digest("hex")};}
function exact(file,expected){const raw=fs.readFileSync(file),p=pin(raw);if(JSON.stringify(p)!==JSON.stringify(expected))throw Error("PIN_MISMATCH "+file);return raw;}
const source=exact(b.source.path,b.source.pin),inputs={};
for(const r of b.inputs){const j=JSON.parse(exact(r.path,r.pin).toString("utf8"));inputs[r.name]=r.field?j[r.field]:j;}
const out=b.output_dir;
fs.writeFileSync(path.join(out,"INPUT_AUTHENTICATION.json"),JSON.stringify({source:b.source,inputs:b.inputs,all_exact:true,query_calls:0},null,2)+"\n",{flag:"wx"});
const {extractSavedThreeDepthClosure}=require(b.source.path);
fs.writeFileSync(path.join(out,"EXTRACTION_STARTED.json"),JSON.stringify({source:b.source.pin,utc:new Date().toISOString(),new_feasibility_calls:0})+"\n",{flag:"wx"});
const result=extractSavedThreeDepthClosure(inputs);
const raw=Buffer.from(JSON.stringify(result)+"\n");
if(raw.length>b.limits.result_bytes)throw Error("RESULT_BYTES_LIMIT");
fs.writeFileSync(path.join(out,"RESULT_DATA.json"),raw,{flag:"wx"});
process.stdout.write(JSON.stringify({status:result.status,result:pin(raw),counts:result.counts,prior_counts:result.prior_counts,elapsed_ms:result.elapsed_ms,new_feasibility_calls:0,Lean_invocations:0})+"\n");
