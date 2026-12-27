import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
const dir=process.argv[2]||".";
const read=n=>fs.readFileSync(path.join(dir,n),"utf8");
const pin=s=>({bytes:Buffer.byteLength(s),sha256:crypto.createHash("sha256").update(s).digest("hex"),git_blob:crypto.createHash("sha1").update("blob "+Buffer.byteLength(s)+"\0").update(s).digest("hex")});
const exact=(name,raw,p)=>{const q=pin(raw);for(const k of ["bytes","sha256","git_blob"])if(q[k]!==p[k])throw Error(name+" "+k);};
const r=JSON.parse(read("REPRODUCTION.json"));
const builder=read("build_source.js"),input=read("BUILD_INPUTS.json"),checker=read("author_check.js"),authorInput=read("AUTHOR_INPUTS.json");
exact("builder",builder,r.builder);exact("build input",input,r.build_input);exact("checker",checker,r.checker);exact("author input",authorInput,r.author_input);
const out=new Function(builder)()(JSON.parse(input));for(const[k,v]of Object.entries(out)){exact(k,v,r.outputs[k]);if(v!==read(r.output_files[k]))throw Error(k+" whole output mismatch");}
const report=JSON.stringify(new Function("input",checker)(JSON.parse(authorInput)),null,2)+"\n";exact("report",report,r.report);if(report!==read("AUTHOR_REPORT.json"))throw Error("Whole report differs");
fs.writeFileSync(path.join(dir,"REPRODUCED_AUTHOR_REPORT.json"),report);
process.stdout.write(JSON.stringify({status:"EXACT",...pin(report)})+"\n");
