const fs = require("fs"), path = require("path"), crypto = require("crypto");
const root = process.argv[2] || __dirname;
const read = p => fs.readFileSync(path.join(root,p),"utf8");
const files = {"AUTHOR_DATA_INPUTS.json":read("AUTHOR_DATA_INPUTS.json")};
for(const row of JSON.parse(files["AUTHOR_DATA_INPUTS.json"]).files) files[row.path]=read(row.path);
const fp = s => {const b=Buffer.from(s,"utf8");return {bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob_sha1:crypto.createHash("sha1").update(Buffer.from("blob "+b.length+"\0")).update(b).digest("hex"),mode:"100644"};};
const report=new Function(read("AUTHOR_DATA_CHECKER.js")+";return verifyFourFifteenth;")()(files,fp);
if(JSON.stringify(report)!==JSON.stringify(JSON.parse(read("AUTHOR_DATA_CHECKS.json")))) throw Error("Deterministic source DATA report mismatch");
if(report.failed_count) throw Error("Source DATA failure");
console.log(JSON.stringify({status:report.status,checks:report.check_count,failures:report.failed_count,native_processes:0,model_processes:0,original_provider_requests:0}));

