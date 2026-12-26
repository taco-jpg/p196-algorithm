const fs=require("fs"),path=require("path"),crypto=require("crypto");
const root=process.argv[2]||__dirname,read=p=>fs.readFileSync(path.join(root,p),"utf8");
const fp=s=>{const b=Buffer.from(s,"utf8");return {bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob_sha1:crypto.createHash("sha1").update(Buffer.from("blob "+b.length+"\0")).update(b).digest("hex"),mode:"100644"};};
const report=new Function(read("ROOT_CONTROL_CHECKER.js")+";return verifyRootNativeControl;")()(JSON.parse(read("ROOT_AUTH_INPUTS.json")),fp);
if(JSON.stringify(report)!==JSON.stringify(JSON.parse(read("ROOT_CONTROL_AUTHENTICATION.json"))))throw Error("Root exact DATA reproduction mismatch");
if(report.failed.length)throw Error("Root control authentication failed");
console.log(JSON.stringify({status:report.status,checks:report.check_count,failed:report.failed.length,native_processes:0,original_requests:0}));

