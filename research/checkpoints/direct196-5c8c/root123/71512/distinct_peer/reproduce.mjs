import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
import {fileURLToPath} from "node:url";
const here=path.dirname(fileURLToPath(import.meta.url));
const root=path.resolve(process.argv[2]||path.join(here,"blobs"));
const exact=(bytes,p)=>{
 const git=crypto.createHash("sha1").update(Buffer.from("blob "+bytes.length+"\0")).update(bytes).digest("hex");
 const sha=crypto.createHash("sha256").update(bytes).digest("hex");
 if(bytes.length!==p.bytes||sha!==p.sha256||git!==(p.git_blob||p.blob))throw Error("Input pin mismatch: "+(p.key||p.git_blob||p.blob));
};
const index=JSON.parse(fs.readFileSync(path.join(here,"input_locators.json"),"utf8"));
const X={};
for(const r of index.files){const bytes=fs.readFileSync(path.join(root,r.git_blob+".txt"));exact(bytes,r);X[r.key]=bytes.toString("utf8");}
const codeBytes=fs.readFileSync(path.join(here,"review.js"));
exact(codeBytes,{bytes:18599,sha256:"8f9a1fa474d855ac07cb2c3e570cedc758bf19112f5f32124993740b4645bb0e",git_blob:"9b27c262bc5c2bb0416e00d431c4f1874862ae9c"});
const H=new Function(X.integrity+";return {pin};")();
const check=new Function(codeBytes.toString("utf8")+";return review151159;")();
const result=check(X,index,H),out=Buffer.from(JSON.stringify(result,null,2)+"\n");
exact(out,{bytes:138532,sha256:"d3dd903dc120946f2aa7190c24acb8e3ae0849e2ee7061e3ac26919878d6e087",git_blob:"54fe2f1a54dd4888f3eaf404562f9051987eee9c"});
fs.writeFileSync(path.join(here,"reproduced_checks.json"),out);
console.log(JSON.stringify({passed:result.passed,failed:result.failed,status:result.status}));
if(result.failed)process.exitCode=1;
