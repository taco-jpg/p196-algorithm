"use strict";
const fs=require("fs"),path=require("path"),crypto=require("crypto");
const dir=process.argv[2]||".",read=n=>fs.readFileSync(path.join(dir,n),"utf8");
const manifest=JSON.parse(read("REPRODUCTION.json"));
for(const [name,p] of Object.entries(manifest.files)){
 const b=Buffer.from(read(name),"utf8");
 const sha=crypto.createHash("sha256").update(b).digest("hex");
 const git=crypto.createHash("sha1").update(Buffer.from("blob "+b.length+"\0")).update(b).digest("hex");
 if(b.length!==p.bytes||sha!==p.sha256||git!==p.git_blob)throw Error("pin: "+name);
}
const build=new Function(read("build.js")+";return build;")();
const check=new Function(read("author_check.js")+";return check;")();
const a=build(JSON.parse(read("BUILD_INPUT.json"))),b=build(JSON.parse(read("BUILD_INPUT.json")));
if(JSON.stringify(a)!==JSON.stringify(b))throw Error("two builds");
const files={source:"ActualElevenOlderThirdSeventeenFourteenSmallCut.lean.txt",audit:"ImportedAudit.lean.txt",metadata:"ENDPOINTS.json",ledger:"CALLER_LEDGER.json"};
for(const [key,name] of Object.entries(files))if(a[key].raw!==read(name))throw Error("output: "+key);
const r1=JSON.stringify(check(JSON.parse(read("AUTHOR_INPUT.json"))),null,2)+"\n";
const r2=JSON.stringify(check(JSON.parse(read("AUTHOR_INPUT.json"))),null,2)+"\n";
if(r1!==r2||r1!==read("AUTHOR_REPORT.json"))throw Error("whole report");
process.stdout.write(r1);
