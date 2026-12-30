"use strict";
const fs=require("fs"),path=require("path"),crypto=require("crypto");
const dir=process.argv[2]||".",read=n=>fs.readFileSync(path.join(dir,n),"utf8");
const manifest=JSON.parse(read("REPRODUCTION.json"));
for(const[n,p]of Object.entries(manifest.files)){
 const b=Buffer.from(read(n),"utf8");
 const sha=crypto.createHash("sha256").update(b).digest("hex");
 const git=crypto.createHash("sha1").update(Buffer.from("blob "+b.length+String.fromCharCode(0))).update(b).digest("hex");
 if(b.length!==p.bytes||sha!==p.sha256||git!==p.git_blob)throw Error("pin "+n);
}
const build=new Function(read("build.js")+";return build;")(),check=new Function(read("author_check.js")+";return check;")();
const a=build(JSON.parse(read("BUILD_INPUT.json"))),b=build(JSON.parse(read("BUILD_INPUT.json")));
if(JSON.stringify(a)!==JSON.stringify(b))throw Error("builds");
const outputFiles={"future_source":"future/HighSeventeenFourteenFourNextCandidates.lean.txt","future_audit":"future/ImportedAudit.lean.txt","future_metadata":"future/ENDPOINTS.json","older_source":"older/HighSeventeenFourteenFourOlderCut.lean.txt","older_audit":"older/ImportedAudit.lean.txt","older_metadata":"older/ENDPOINTS.json","plan":"PLAN.json"};
for(const[k,n]of Object.entries(outputFiles))if(a[k].raw!==read(n))throw Error("output "+k);
const r1=JSON.stringify(check(JSON.parse(read("AUTHOR_INPUT.json"))),null,2)+"\n";
const r2=JSON.stringify(check(JSON.parse(read("AUTHOR_INPUT.json"))),null,2)+"\n";
if(r1!==r2||r1!==read("AUTHOR_REPORT.json"))throw Error("reports");
process.stdout.write(r1);
