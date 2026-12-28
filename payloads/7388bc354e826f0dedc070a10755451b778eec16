"use strict";
const fs=require("fs"),path=require("path"),crypto=require("crypto");
const root=process.argv[2]||".",index=JSON.parse(fs.readFileSync(path.join(root,"INDEX.json"),"utf8"));
const hash=(alg,b)=>crypto.createHash(alg).update(b).digest("hex");
const verify=(raw,p)=>{const b=Buffer.from(raw,"utf8");if(b.length!==p.bytes||hash("sha256",b)!==p.sha256||hash("sha1",Buffer.concat([Buffer.from("blob "+b.length+"\0"),b]))!==p.git_blob)throw Error("pin mismatch "+(p.path||p.git_blob));};
const files={};for(const p of index.files){const raw=fs.readFileSync(path.join(root,p.path),"utf8");verify(raw,p);files[p.path]=raw;}
const inputRaw=[0,1,2,3].map(j=>files["BUILD_INPUT.part"+j+".txt"]).join("");verify(inputRaw,index.assembled_input);
const I=JSON.parse(inputRaw),O=Object.fromEntries(Object.entries(index.outputs).map(([k,p])=>[k,{raw:files[p],pin:index.output_pins[k]}]));
const check=new Function(files["AUTHOR_CHECK.js"]+";return check;")(),A={build_input:I,outputs:O},first=JSON.stringify(check(A),null,2)+"\n",second=JSON.stringify(check(A),null,2)+"\n";
if(first!==files["AUTHOR_REPORT.json"]||second!==first)throw Error("whole author report mismatch");
const build=new Function(files["BUILD.js"]+";return build;")(),b1=build(I),b2=build(I);
if(JSON.stringify(b1)!==JSON.stringify(b2))throw Error("two builds differ");
for(const [k,p]of Object.entries(index.outputs))if(b1[k].raw!==files[p])throw Error("whole source output mismatch "+k);
process.stdout.write(JSON.stringify({status:"PASS_AUTHOR_SOURCE_REPRODUCTION",checks:JSON.parse(first).checks_count,findings:JSON.parse(first).findings_count,native:0})+"\n");
