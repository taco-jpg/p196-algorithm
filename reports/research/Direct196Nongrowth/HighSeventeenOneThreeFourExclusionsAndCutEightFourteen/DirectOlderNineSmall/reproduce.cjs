const fs=require("fs"),path=require("path"),crypto=require("crypto");
const root=process.argv[2]||".",read=n=>fs.readFileSync(path.join(root,n),"utf8");
const manifest=JSON.parse(read("REPRODUCTION.json"));
for(const [name,p] of Object.entries(manifest.files)){
 const b=Buffer.from(read(name),"utf8"),sha=crypto.createHash("sha256").update(b).digest("hex"),git=crypto.createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length+"\0"),b])).digest("hex");
 if(b.length!==p.bytes||sha!==p.sha256||git!==p.git_blob)throw Error("pin mismatch "+name);
}
const B=JSON.parse(read("BUILD_INPUT.json")),build=new Function(read("build.js")+";return build;")(),o=build(B),o2=build(B);
if(JSON.stringify(o)!==JSON.stringify(o2))throw Error("two build mismatch");
for(const [name,file] of [["source","HighSeventeenNineThirteenthSmall.lean.txt"],["audit","ImportedAudit.lean.txt"],["metadata","ENDPOINTS.json"],["note","ARGUMENT.json"]])if(o[name].raw!==read(file))throw Error("output mismatch "+name);
const I=JSON.parse(read("AUTHOR_INPUT.json")),check=new Function(read("author_check.js")+";return check;")(),r1=JSON.stringify(check(I),null,2)+"\n",r2=JSON.stringify(check(I),null,2)+"\n";
if(r1!==r2||r1!==read("AUTHOR_REPORT.json"))throw Error("report mismatch");
if(I.build_input.data.program.raw!==read("adjacent_data.js")||I.build_input.data.input.raw!==read("ADJACENT_INPUT.json")||I.build_input.data.report.raw!==read("ADJACENT_REPORT.json"))throw Error("data custody mismatch");
process.stdout.write(JSON.stringify({status:"PASS_SOURCE_ONLY_UNCOMPILED",checks:JSON.parse(r1).checks_passed,findings:JSON.parse(r1).findings_count,native:0})+"\n");
