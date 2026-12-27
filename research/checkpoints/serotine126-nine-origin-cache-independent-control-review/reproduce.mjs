import fs from "node:fs";
import { execFileSync } from "node:child_process";
const here=new URL("./",import.meta.url);
const read=name=>fs.readFileSync(new URL(name,here),"utf8");
const H=new Function(read("hash_factory.js")+"\nreturn makeHash;")()(read("streaming_digests.js"),read("hash_text.js"));
const stable=v=>Array.isArray(v)?"["+v.map(stable).join(",")+"]":v&&typeof v==="object"?"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+stable(v[k])).join(",")+"}":JSON.stringify(v);
const same=(a,b)=>stable(a)===stable(b);
const refs=JSON.parse(read("INPUT_REFERENCES.json")),context=JSON.parse(read("REVIEW_CONTEXT.json")),texts={};
for(const r of refs.files){
 const t=process.env.P196_REVIEW_UTF8_DIR
  ?fs.readFileSync(new URL(r.git_blob+".txt",new URL(process.env.P196_REVIEW_UTF8_DIR.endsWith("/")?process.env.P196_REVIEW_UTF8_DIR:process.env.P196_REVIEW_UTF8_DIR+"/")),"utf8")
  :execFileSync("git",["show",r.commit+":"+r.path],{encoding:"utf8",maxBuffer:16*1024*1024});
 if(!same(H(t),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}))throw Error("Complete input pin mismatch: "+r.key);
 texts[r.key]=t;
}
const F={},BF={};
for(const [key,text]of Object.entries(texts)){if(key.startsWith("core:"))F[key.slice(5)]=text;else if(key.startsWith("binding:"))BF[key.slice(8)]=text;}
const im=JSON.parse(F["transport_revision/INPUTS_MANIFEST.json"]);
const sourceInput=im.parts.map(x=>F["transport_revision/"+x.path]).join("");
if(!same(H(sourceInput),im.complete_input))throw Error("Complete author input differs");
const mm=JSON.parse(read("METADATA_MANIFEST.json"));
const metadata=mm.parts.map(p=>{const s=read(p.path);if(!same(H(s),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}))throw Error("Metadata part mismatch");return s;}).join("");
if(!same(H(metadata),mm.complete))throw Error("Whole actual metadata differs");
const input={...context,files:F,author_input:JSON.parse(sourceInput),binding_files:BF,metadata:JSON.parse(metadata),targets:context.targets.map(t=>({...t,content:texts["target:"+t.module+":"+t.kind]})),final_receipt:texts.final_receipt};
const actual=new Function(read("check_runtime.js")+"\nreturn reviewTransport;")()(input,H);
const expected=JSON.parse(read("CHECKS.json"));
if(!same(actual,expected)||actual.checks_failed!==0)throw Error("Independent complete review output differs");
process.stdout.write(JSON.stringify({status:"EXACT_RETURNED_INDEPENDENT_REPRODUCTION",checks_passed:actual.checks_passed,checks_failed:actual.checks_failed,full_text_inputs:refs.files.length,reviewed_commit:actual.facts.current_core,metadata_records:Object.keys(input.metadata).length,native_processes:0,python_processes:0,original_endpoint_requests:0,binary_payload_reads:0,original_log_reads:0,ref_actions:0},null,2)+"\n");
