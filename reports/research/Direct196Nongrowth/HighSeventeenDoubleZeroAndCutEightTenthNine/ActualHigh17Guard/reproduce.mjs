import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
const dir=process.argv[2]||".";
const read=p=>fs.readFileSync(path.join(dir,p),"utf8");
const pin=s=>{const b=Buffer.from(s,"utf8");return{bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.from("blob "+b.length+"\0")).update(b).digest("hex")};};
const manifest=JSON.parse(read("REPRODUCTION.json"));
for(const f of manifest.files){const p=pin(read(f.path));for(const k of ["bytes","sha256","git_blob"])if(p[k]!==f[k])throw Error("pin "+f.path+" "+k);}
const build=new Function(read("build_source.js"))();
const input=JSON.parse(read("BUILD_INPUTS.json"));
const a=build(input),b=build(JSON.parse(read("BUILD_INPUTS.json")));
if(JSON.stringify(a)!==JSON.stringify(b))throw Error("two builds differ");
const paths={source:"P196/Direct196Nongrowth/ActualElevenOlderThirdSeventeenFutureGuard.lean.txt",audit:"ImportedAudit.lean.txt",metadata:"ENDPOINTS.json",ledger:"CALLER_LEDGER.json",note:"PROOF.md"};
for(const[k,p]of Object.entries(paths))if(a[k].raw!==read(p))throw Error("output "+k);
const check=new Function(read("author_check.js"))(),j=read("AUTHOR_INPUTS.json");
const r1=JSON.stringify(check(JSON.parse(j)),null,2)+"\n",r2=JSON.stringify(check(JSON.parse(j)),null,2)+"\n";
if(r1!==r2||r1!==read("AUTHOR_REVIEW.json"))throw Error("whole author report");
console.log(JSON.stringify({status:JSON.parse(r1).status,counts:JSON.parse(r1).counts,files:manifest.files.length,two_builds_exact:true,two_reports_exact:true,native:0}));
