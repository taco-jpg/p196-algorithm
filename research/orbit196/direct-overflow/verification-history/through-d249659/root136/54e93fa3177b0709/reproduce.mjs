import fs from "node:fs";
import path from "node:path";
const root=path.resolve(process.argv[2]||".");
const manifest=JSON.parse(fs.readFileSync(path.join(root,"input_manifest.json"),"utf8"));
const H=new Function(fs.readFileSync(path.join(root,"checksum_support.js"),"utf8"))();
const B={};
for(const f of manifest.paths){
 const local=path.resolve(root,"inputs",f.path);
 if(!local.startsWith(path.resolve(root,"inputs")+path.sep))throw new Error("unsafe input path");
 B[f.path]=fs.readFileSync(local,"utf8");
 const p=H.pin(B[f.path]);
 for(const k of ["bytes","sha256","git_blob"])if(p[k]!==f[k])throw new Error("input identity differs: "+f.path+" "+k);
}
const {reviewCoupledFifth}=new Function(fs.readFileSync(path.join(root,"source_api_review.js"),"utf8"))();
const result=reviewCoupledFifth(B,manifest,H);
const out=path.join(root,"reproduced_checks.json");
fs.writeFileSync(out,JSON.stringify(result,null,2)+"\n");
process.stdout.write(JSON.stringify({status:result.status,passed:result.passed,failed:result.failed,output:out,native_actions:0})+"\n");
process.exitCode=result.failed?1:0;
