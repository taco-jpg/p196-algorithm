import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
const root=process.argv[2]||".";
const manifest=JSON.parse(fs.readFileSync(path.join(root,"REPRODUCTION.json"),"utf8"));
function pin(raw){const b=Buffer.from(raw,"utf8");return{bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length+"\0"),b])).digest("hex")};}
function read(name,expected){const raw=fs.readFileSync(path.join(root,name),"utf8"),p=pin(raw);for(const k of["bytes","sha256","git_blob"])if(p[k]!==expected[k])throw Error("pin "+name+" "+k);return raw;}
const checker=read("CHECK.js",manifest.checker);
let input;
if(fs.existsSync(path.join(root,"INPUTS.json")))input=read("INPUTS.json",manifest.input);
else input=manifest.input_parts.map(x=>read(x.filename,x)).join("");
const ip=pin(input);for(const k of["bytes","sha256","git_blob"])if(ip[k]!==manifest.input[k])throw Error("joined input "+k);
const run=new Function(checker+"return review;")();
const output=JSON.stringify(run(JSON.parse(input)),null,2)+"\n";
const expected=manifest.output,op=pin(output);for(const k of["bytes","sha256","git_blob"])if(op[k]!==expected[k])throw Error("report "+k);
fs.writeFileSync(path.join(root,"REPRODUCED_REVIEW.json"),output);
console.log(JSON.stringify({passed:manifest.passed,findings:manifest.findings,complete_report_exact:true,...op}));
