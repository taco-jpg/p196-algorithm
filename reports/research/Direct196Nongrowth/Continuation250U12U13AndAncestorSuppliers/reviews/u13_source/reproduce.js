"use strict";
const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto");
const root=path.resolve(process.argv[2]||__dirname);
const read=n=>fs.readFileSync(path.join(root,n));
const pin=b=>({bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.from("blob "+b.length+"\0")).update(b).digest("hex")});
const manifest=JSON.parse(read("INPUTS_MANIFEST.json")),input={},bindings={};
function requirePin(name,b,e){const p=pin(b);for(const k of ["bytes","sha256","git_blob"])if(p[k]!==e[k])throw Error(name+" "+k+" differs");bindings[name]=p;return b;}
for(const [k,v] of Object.entries(manifest.inputs))input[k]=requirePin(k,fs.readFileSync(v.path),v).toString("utf8");
for(const [n,v] of Object.entries(manifest.artifacts))requirePin(n,read(n),v);
const result=(0,eval)(read("review_source.js").toString("utf8"))(input);
for(const [n,x] of [["COMBINED_SOURCE_REVIEW.json",result],["GENERIC_SOURCE_REVIEW.json",result.generic],["ACTUAL_SOURCE_REVIEW.json",result.actual]]){
 const actual=Buffer.from(JSON.stringify(x,null,2)+"\n");if(!actual.equals(read(n)))throw Error("Whole report differs "+n);
}
const out={schema:"p196-paired-thirteen-local-data-review-replay-v1",status:"PASS_THREE_WHOLE_REPORTS_BYTE_EXACT",node:process.version,bindings,checks:result.check_count,findings:result.finding_count,native_processes:0,provider_original_acquisitions:0,ref_mutations:0};
fs.writeFileSync(path.join(root,"LOCAL_REPRODUCTION.json"),JSON.stringify(out,null,2)+"\n");
process.stdout.write(JSON.stringify({status:out.status,checks:out.checks,findings:out.findings,report:bindings["COMBINED_SOURCE_REVIEW.json"]})+"\n");
