import {readFileSync} from "node:fs";
const read=p=>readFileSync(new URL(p,import.meta.url),"utf8");
const D=Function(read("streaming_digests.js")+"\nreturn makeStreamingDigests;")()();
const H=Function("D",read("hash_text.js")+"\nreturn hashText;")(D);
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const require=(ok,msg)=>{if(!ok)throw Error(msg);};
const manifest=JSON.parse(read("INPUT_MANIFEST.json"));
let text="";
for(const part of manifest.parts){
 const body=read("../"+part.path);
 require(same(H(body),{bytes:part.bytes,sha256:part.sha256,git_blob:part.git_blob}),"input part "+part.path);
 text+=body;
}
require(same(H(text),{bytes:manifest.bytes,sha256:manifest.sha256,git_blob:manifest.git_blob}),"complete input");
const input=JSON.parse(text);
const built=Function(read("build_intake.js")+"\nreturn buildNextHistoryIntake;")()(input,H);
const result=Function(read("check_intake.js")+"\nreturn checkNextHistoryIntake;")()(input,built,H);
require(result.checks_failed===0,"static check failure");
require(same(result,JSON.parse(read("AUTHOR_CHECKS.json"))),"saved author report");
const outputs=JSON.parse(read("GENERATED_OUTPUTS.json"));
require(outputs.length===Object.keys(built.files).length,"complete output count");
for(const item of outputs){
 require(built.files[item.path]===read("../"+item.path),"complete returned output "+item.path);
 require(same(H(built.files[item.path]),{bytes:item.bytes,sha256:item.sha256,git_blob:item.git_blob}),"output pin");
}
console.log(JSON.stringify({status:"PASS",checks_passed:result.checks_passed,checks_failed:result.checks_failed,outputs:outputs.length,original_requests:0,native_processes:0,opaque_payload_reads:0}));
