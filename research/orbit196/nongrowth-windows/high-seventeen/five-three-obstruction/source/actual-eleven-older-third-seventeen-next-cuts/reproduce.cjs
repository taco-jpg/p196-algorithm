"use strict";
const fs=require("fs"),path=require("path"),crypto=require("crypto");
const dir=process.argv[2]||".",read=n=>fs.readFileSync(path.join(dir,n),"utf8"),M=JSON.parse(read("REPRODUCTION.json"));
for(const [n,p]of Object.entries(M.files)){const b=Buffer.from(read(n),"utf8"),s=crypto.createHash("sha256").update(b).digest("hex"),g=crypto.createHash("sha1").update(Buffer.from("blob "+b.length+"\0")).update(b).digest("hex");if(b.length!==p.bytes||s!==p.sha256||g!==p.git_blob)throw Error("pin "+n);}
const build=new Function(read("build.js")+";return build;")(),a=build(JSON.parse(read("BUILD_INPUT.json"))),b=build(JSON.parse(read("BUILD_INPUT.json")));
if(JSON.stringify(a)!==JSON.stringify(b))throw Error("two builds");
for(const[k,n]of Object.entries(M.output_paths))if(a[k].raw!==read(n))throw Error("output "+k);
const check=new Function(read("author_check.js")+";return check;")(),x=JSON.stringify(check(JSON.parse(read("AUTHOR_INPUT.json"))),null,2)+"\n",y=JSON.stringify(check(JSON.parse(read("AUTHOR_INPUT.json"))),null,2)+"\n";
if(x!==y||x!==read("AUTHOR_REPORT.json"))throw Error("report");
process.stdout.write(x);
