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
const a=Function(read("build_received_history6.js")+"\nreturn buildReceivedHistorySix;")()(input.received,H);
const b=Function(read("build_existing_history3.js")+"\nreturn buildExistingHistoryThree;")()(input.existing,H);
require(input.existing.base_union110_text===a.unionText,"same generated110 input");
require(input.existing.template===read("existing_history3.template.py.txt"),"exact template");
const result=Function(read("check_restoration.js")+"\nreturn checkNextEightRestoration;")()(input,a,b,H);
require(result.failures===0&&same(result,JSON.parse(read("AUTHOR_CHECKS.json"))),"saved full author report");
const files={"restore_received_history6.py":a.installer,"EXTRA_RECEIVED_HISTORY6_PLAN.json":a.planText,
 "PROVIDER_UNION110.json":a.unionText,"restore_existing_history3.py":b.installer,
 "EXTRA_EXISTING_HISTORY3_PLAN.json":b.planText,"PROVIDER_UNION111.json":b.union111Text,
 "PROVIDER_UNION114.json":b.union114Text,...a.case_files};
const outputs=JSON.parse(read("GENERATED_OUTPUTS.json"));
require(outputs.length===Object.keys(files).length,"all generated outputs");
for(const item of outputs){
 require(files[item.path]===read("../"+item.path),"complete returned output "+item.path);
 require(same(H(files[item.path]),{bytes:item.bytes,sha256:item.sha256,git_blob:item.git_blob}),"output pin");
}
console.log(JSON.stringify({status:"PASS",checks:result.checks,failures:result.failures,outputs:outputs.length,python:0,lean:0,native:0,original_requests:0,opaque_payload_reads:0}));
