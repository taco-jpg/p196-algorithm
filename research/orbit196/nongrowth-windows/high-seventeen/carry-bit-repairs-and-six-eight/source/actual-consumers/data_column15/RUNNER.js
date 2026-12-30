"use strict";
const fs=require("fs"),path=require("path"),crypto=require("crypto");
const root=process.argv[2]||".",index=JSON.parse(fs.readFileSync(path.join(root,"REPRODUCTION.json"),"utf8"));
const hash=(alg,b)=>crypto.createHash(alg).update(b).digest("hex");
const check=(raw,p)=>{const b=Buffer.from(raw,"utf8");if(b.length!==p.bytes||hash("sha256",b)!==p.sha256||hash("sha1",Buffer.concat([Buffer.from("blob "+b.length+"\0"),b]))!==p.git_blob)throw Error("pin mismatch "+(p.path||p.git_blob));};
const files={};
for(const f of index.files){const raw=fs.readFileSync(path.join(root,f.path),"utf8");check(raw,f);files[f.path]=raw;}
const raw=[0,1,2,3].map(i=>files["DATA.part"+i+".txt"]).join("");check(raw,index.assembled_report);
const run=new Function(files["PROGRAM.js"]+";return run;")(),input=JSON.parse(files["INPUT.json"]);
const first=JSON.stringify(run(input))+"\n",second=JSON.stringify(run(input))+"\n";
if(first!==raw||second!==raw)throw Error("whole report mismatch");
process.stdout.write(JSON.stringify({status:"PASS_COMPLETE_LOCAL_DATA_REPRODUCTION",bytes:Buffer.byteLength(raw),sha256:hash("sha256",Buffer.from(raw)),counts:JSON.parse(raw).counts,native:0})+"\n");
