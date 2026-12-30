"use strict";
const fs=require("fs"),crypto=require("crypto"),path=require("path");
const bpath=process.argv[2],b=JSON.parse(fs.readFileSync(bpath,"utf8"));
function pin(raw){return{git_blob:crypto.createHash("sha1").update(Buffer.from("blob "+raw.length+"\0")).update(raw).digest("hex"),bytes:raw.length,sha256:crypto.createHash("sha256").update(raw).digest("hex")};}
function exact(file,expected){const raw=fs.readFileSync(file),p=pin(raw);if(JSON.stringify(p)!==JSON.stringify(expected))throw Error("PIN_MISMATCH "+file);return raw;}
function record(name,obj){const raw=Buffer.from(JSON.stringify(obj,null,2)+"\n");fs.writeFileSync(path.join(b.output_dir,name),raw,{flag:"wx"});return pin(raw);}
try{
 const source=exact(b.source.path,b.source.pin),inputs={};
 for(const r of b.inputs){
  const raw=exact(r.path,r.pin),text=raw.toString("utf8");
  const j=r.format==="jsonl"?text.trimEnd().split("\n").map(JSON.parse):JSON.parse(text);
  inputs[r.name]=r.field?j[r.field]:j;
 }
 record("INPUT_AUTHENTICATION.json",{source:b.source,inputs:b.inputs,all_exact:true,query_calls:0});
 const {extractSelected16ShorterClosure}=require(b.source.path);
 record("EXTRACTION_STARTED.json",{source:b.source.pin,utc:new Date().toISOString(),new_feasibility_calls:0});
 const result=extractSelected16ShorterClosure(inputs);
 const raw=Buffer.from(JSON.stringify(result)+"\n");
 if(raw.length>b.limits.result_bytes)throw Error("RESULT_BYTES_LIMIT");
 fs.writeFileSync(path.join(b.output_dir,"RESULT_DATA.json"),raw,{flag:"wx"});
 process.stdout.write(JSON.stringify({status:result.status,result:pin(raw),counts:result.counts,forced_counts:result.forced_counts,seed_counts:result.seed_counts,elapsed_ms:result.elapsed_ms,new_feasibility_calls:0,Lean_invocations:0})+"\n");
}catch(e){
 try{record("FAILURE.json",{status:"EXTRACTION_FAILED_NO_RESULT_ADOPTED",error:String(e),stack:e&&e.stack||null,new_feasibility_calls:0,Lean_invocations:0});}catch(writeError){process.stderr.write("FAILURE_RETENTION_ERROR "+String(writeError)+"\n");}
 process.stderr.write((e&&e.stack||String(e))+"\n");process.exitCode=1;
}
