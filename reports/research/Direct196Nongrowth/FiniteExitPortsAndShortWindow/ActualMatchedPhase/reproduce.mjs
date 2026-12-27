import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
const dir=path.resolve(process.argv[2]||".");
const m=JSON.parse(fs.readFileSync(path.join(dir,"REPRODUCTION.json"),"utf8"));
function pin(b){return{bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length+"\0"),b])).digest("hex")};}
const raw={};
for(const a of m.artifacts){const b=fs.readFileSync(path.join(dir,a.name)),p=pin(b);for(const k of ["bytes","sha256","git_blob"])if(p[k]!==a[k])throw Error(a.name+" "+k);raw[a.name]=b.toString("utf8");}
const result=new Function(raw[m.program_name])()(JSON.parse(raw[m.input_name]));
for(const [name,text]of Object.entries(result.outputs)){if(text!==raw[name])throw Error("Output differs: "+name);}
console.log(JSON.stringify({status:"AUTHOR_WHOLE_REPRODUCTION_EXACT",checks:result.report.passed,findings:result.report.findings.length,outputs:Object.fromEntries(Object.entries(result.outputs).map(([n,s])=>[n,pin(Buffer.from(s))])),native:0,independent_consumer_review_pending:true}));
