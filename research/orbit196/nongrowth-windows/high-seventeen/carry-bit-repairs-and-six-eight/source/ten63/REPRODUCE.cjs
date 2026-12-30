"use strict";
const fs=require("fs"),path=require("path"),crypto=require("crypto");
const root=process.argv[2]||".",index=JSON.parse(fs.readFileSync(path.join(root,"INDEX.json"),"utf8"));
const hash=(alg,b)=>crypto.createHash(alg).update(b).digest("hex");
const verify=(raw,p)=>{const b=Buffer.from(raw,"utf8");if(b.length!==p.bytes||hash("sha256",b)!==p.sha256||hash("sha1",Buffer.concat([Buffer.from("blob "+b.length+"\0"),b]))!==p.git_blob)throw Error("pin mismatch "+(p.path||p.git_blob));};
const files={};for(const p of index.files){const raw=fs.readFileSync(path.join(root,p.path),"utf8");verify(raw,p);files[p.path]=raw;}
const A=JSON.parse(files["AUTHOR_INPUT.json"]),check=new Function(files["AUTHOR_CHECK.js"]+";return check;")();
const a=JSON.stringify(check(A),null,2)+"\n",b=JSON.stringify(check(A),null,2)+"\n";
if(a!==b||a!==files["AUTHOR_REPORT.json"])throw Error("two whole reports differ");
const build=new Function(files["BUILD.js"]+";return build;")(),I=JSON.parse(files["BUILD_INPUT.json"]),x=build(I),y=build(I);
if(JSON.stringify(x)!==JSON.stringify(y))throw Error("two whole builds differ");
for(const [name,p]of Object.entries(index.outputs))if(x[name].raw!==files[p])throw Error("output mismatch "+name);
process.stdout.write(JSON.stringify({status:"PASS_SOURCE_ONLY_REPAIR_REPRODUCTION",checks:JSON.parse(a).checks_count,findings:JSON.parse(a).findings_count,native:0,budget:index.budget})+"\n");
