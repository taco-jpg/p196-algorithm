const fs=require("fs"),crypto=require("crypto"),path=require("path");
const dir=__dirname,repro=JSON.parse(fs.readFileSync(path.join(dir,"REPRODUCTION.json"),"utf8"));
const hash=(algorithm,b)=>crypto.createHash(algorithm).update(b).digest("hex");
for(const f of repro.files){const b=fs.readFileSync(path.join(dir,f.path));if(b.length!==f.bytes||hash("sha256",b)!==f.sha256||hash("sha1",Buffer.concat([Buffer.from("blob "+b.length+"\0"),b]))!==f.git_blob)throw Error("pin "+f.path);}
const read=f=>fs.readFileSync(path.join(dir,f),"utf8"),json=f=>JSON.parse(read(f)),eq=(a,b,label)=>{if(JSON.stringify(a)!==JSON.stringify(b))throw Error(label);};
const build=new Function(read("BUILDER.js")+"return sharpenSixEight;")(),a=build(json("BUILD_INPUT.json")),b=build(json("BUILD_INPUT.json"));
eq(a,b,"two builds");eq(a.source,read("OneFiveTwoSixEightRefinement.lean"),"source");eq(a.audit,read("OneFiveTwoSixEightRefinementAudit.lean"),"audit");eq(a.delta,json("EXACT_DELTA.json"),"delta");
const author=new Function(read("AUTHOR.js")+"return checkSixEightSharpCompact;")(),r1=author(json("AUTHOR_INPUT.json")),r2=author(json("AUTHOR_INPUT.json"));
eq(r1,r2,"two author reports");eq(r1,json("AUTHOR_REPORT.json"),"author report");
const linear=new Function(read("LINEAR.js")+"return runLinearAuthor;")()(json("LINEAR_INPUT.json"));eq(linear,json("LINEAR_REPORT.json"),"linear delta");
console.log(JSON.stringify({status:"PASS_SOURCE_ONLY_UNCOMPILED",author_checks:r1.check_count,linear_checks:linear.checks.length,new_implications:linear.implications,native_executions:0}));