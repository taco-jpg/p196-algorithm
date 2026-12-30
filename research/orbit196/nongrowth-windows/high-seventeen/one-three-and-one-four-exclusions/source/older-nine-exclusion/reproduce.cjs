const fs=require("fs"),path=require("path"),crypto=require("crypto");
const root=process.argv[2]||".",read=n=>fs.readFileSync(path.join(root,n),"utf8"),manifest=JSON.parse(read("REPRODUCTION.json"));
for(const[n,p]of Object.entries(manifest.files)){const b=Buffer.from(read(n),"utf8"),sha=crypto.createHash("sha256").update(b).digest("hex"),git=crypto.createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length+"\0"),b])).digest("hex");if(b.length!==p.bytes||sha!==p.sha256||git!==p.git_blob)throw Error("pin "+n);}
const B=JSON.parse(read("BUILD_INPUT.json")),build=new Function(read("build.js")+";return build;")(),o=build(B),o2=build(B);
if(JSON.stringify(o)!==JSON.stringify(o2))throw Error("build repeat");
for(const[n,f]of [["source","HighSeventeenFourteenSmallThirteenth.lean.txt"],["audit","ImportedAudit.lean.txt"],["metadata","ENDPOINTS.json"],["note","ARGUMENT.json"]])if(o[n].raw!==read(f))throw Error("output "+n);
const I=JSON.parse(read("AUTHOR_INPUT.json")),check=new Function(read("author_check.js")+";return check;")(),a=JSON.stringify(check(I),null,2)+"\n",b=JSON.stringify(check(I),null,2)+"\n";
if(a!==b||a!==read("AUTHOR_REPORT.json"))throw Error("report mismatch");
process.stdout.write(JSON.stringify({status:"PASS_SOURCE_ONLY_UNCOMPILED",checks:JSON.parse(a).checks_passed,findings:JSON.parse(a).findings_count,native:0})+"\n");
