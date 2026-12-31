import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
const root=path.resolve(process.argv[2]||".");
const manifest=JSON.parse(fs.readFileSync(path.join(root,"checks/input_manifest.json"),"utf8"));
const B={};
function pin(raw){return {bytes:raw.length,sha256:crypto.createHash("sha256").update(raw).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.from("blob "+raw.length+"\0")).update(raw).digest("hex")};}
for(const r of manifest.inputs){
 const p=path.resolve(root,r.relative_path);
 if(!p.startsWith(root+path.sep))throw Error("Unsafe input path");
 const raw=fs.readFileSync(p),got=pin(raw);
 for(const k of ["bytes","sha256","git_blob"])if(got[k]!==r[k])throw Error("Input differs: "+r.key+" "+k);
 B[r.key]=raw.toString("utf8");
}
const check=new Function(fs.readFileSync(path.join(root,"checks/author_check.function.js"),"utf8"))();
const result=check(B);
process.stdout.write(JSON.stringify(result,null,2)+"\n");
process.exitCode=result.failed?1:0;
