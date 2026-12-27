import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
import {execFileSync} from "node:child_process";
const here=path.dirname(fileURLToPath(import.meta.url)),read=n=>fs.readFileSync(path.join(here,n),"utf8");
const make=new Function(read("streaming_digests.js")+";return makeStreamingDigests;")();
const H=new Function("D",read("hash_text.js")+";return hashText;")(make());
const spec=JSON.parse(read("INPUT_LOCATIONS.json")),input=JSON.parse(read(spec.git_evidence));
for(const x of spec.files){
 const s=execFileSync("git",["show",x.commit+":"+x.path],{encoding:"utf8",maxBuffer:8*1024*1024});
 if(JSON.stringify(H(s))!==JSON.stringify(x.pin))throw Error("Complete input pin: "+x.field);
 input[x.field]=s;
}
const verify=new Function(read("verify_received_three.js")+";return verifyReceivedThree;")(),result=verify(input,H);
if(JSON.stringify(result)!==JSON.stringify(JSON.parse(read("ROOT_RECEIVING_REVIEW.json"))))throw Error("Returned review differs");
process.stdout.write(JSON.stringify({status:result.status,checks_passed:result.checks_passed,checks_failed:result.checks_failed})+"\n");
if(result.checks_failed)process.exitCode=1;
