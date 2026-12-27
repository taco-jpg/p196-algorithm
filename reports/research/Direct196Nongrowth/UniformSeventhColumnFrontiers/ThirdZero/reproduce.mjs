import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
const root=process.argv[2]||".";
const read=n=>fs.readFileSync(path.join(root,n),"utf8");
const pin=s=>{const b=Buffer.from(s,"utf8");return{bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.from("blob "+b.length+"\0")).update(b).digest("hex")};};
const manifest=JSON.parse(read("REPRODUCTION.json"));
for(const f of manifest.required_local_files){const actual=pin(read(f.name));if(JSON.stringify(actual)!==JSON.stringify(f.pin))throw Error("Input pin mismatch: "+f.name);}
const input=JSON.parse(read("AUTHOR_INPUT.json"));
const report=new Function(read("author_check.js"))()(input);
const raw=JSON.stringify(report,null,2)+"\n";
if(raw!==read("AUTHOR_REVIEW.json"))throw Error("Whole report differs");
const again=new Function(read("author_check.js"))()(JSON.parse(read("AUTHOR_INPUT.json")));
if(JSON.stringify(again,null,2)+"\n"!==raw)throw Error("Second whole report differs");
const built=new Function(input.source_builder)()(input.source_input);
for(const[k,v]of Object.entries(input.outputs))if(built[k]!==v)throw Error("Whole source reconstruction differs: "+k);
console.log(JSON.stringify({status:"PASS_EXACT",report:pin(raw),passed:report.passed,findings:report.findings.length,outputs:Object.fromEntries(Object.entries(built).map(([k,v])=>[k,pin(v)])),native:0,provider_original:0,ref:0},null,2));
