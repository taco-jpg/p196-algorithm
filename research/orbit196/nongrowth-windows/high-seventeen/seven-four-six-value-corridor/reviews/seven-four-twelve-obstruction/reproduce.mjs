import fs from "node:fs";
import crypto from "node:crypto";
const read=p=>fs.readFileSync(new URL(p,import.meta.url),"utf8");
const pin=s=>({bytes:Buffer.byteLength(s),sha256:crypto.createHash("sha256").update(s).digest("hex"),git_blob:crypto.createHash("sha1").update("blob "+Buffer.byteLength(s)+String.fromCharCode(0)).update(s).digest("hex")});
const receipt=JSON.parse(read("./RECEIPT.json")),inputRaw=read("./INPUT.json"),code=read("./check.js"),expected=read("./REPORT.json");
for(const[s,p]of[[inputRaw,receipt.input],[code,receipt.checker],[expected,receipt.report]])if(JSON.stringify(pin(s))!==JSON.stringify(p))throw Error("Exact body pin");
const input=JSON.parse(inputRaw),a=new Function("input",code)(input),b=new Function("input",code)(input);
if(a!==b||a!==expected)throw Error("Whole independent report mismatch");
const r=JSON.parse(a);process.stdout.write(JSON.stringify({status:r.status,checks:r.checks,findings:r.findings,source:r.source,audit:r.audit,native:0},null,2)+"\n");
