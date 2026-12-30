import fs from "node:fs";
import crypto from "node:crypto";
const read=p=>fs.readFileSync(new URL(p,import.meta.url),"utf8");
const pin=s=>({bytes:Buffer.byteLength(s),sha256:crypto.createHash("sha256").update(s).digest("hex"),git_blob:crypto.createHash("sha1").update("blob "+Buffer.byteLength(s)+String.fromCharCode(0)).update(s).digest("hex")});
const receipt=JSON.parse(read("./RECEIPT.json")),inputRaw=read("./INPUT.json"),code=read("./build.js");
if(JSON.stringify(pin(inputRaw))!==JSON.stringify(receipt.input)||JSON.stringify(pin(code))!==JSON.stringify(receipt.builder))throw Error("input/code pins");
const first=new Function("input",code)(JSON.parse(inputRaw)),second=new Function("input",code)(JSON.parse(inputRaw));
const names={handoff:"HANDOFF.json",endpoints:"ENDPOINTS.json",report:"REPORT.json"};
for(const[k,v]of Object.entries(first)){
 if(v!==second[k]||v!==read("./"+names[k])||JSON.stringify(pin(v))!==JSON.stringify(receipt.outputs[k]))throw Error("whole output "+k);
}
process.stdout.write(JSON.stringify({status:"PASS_INACTIVE_METADATA_ONLY",checks:JSON.parse(first.report).checks,native:0},null,2)+"\n");
