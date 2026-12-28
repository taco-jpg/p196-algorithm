import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
const root=path.dirname(fileURLToPath(import.meta.url));
const read=p=>fs.readFileSync(path.join(root,p),"utf8");
const manifest=JSON.parse(read("reproduction.json"));
const {H,U}=new Function(read("context/utilities.js")+";return {H,U};")();
for(const f of manifest.files){
 const p=H.textPin(read(f.path));
 for(const k of["bytes","sha256","git_blob"])if(p[k]!==f.pin[k])throw Error("Pin mismatch "+f.path+" "+k);
}
const saved=JSON.parse(read("review/report.json"));
if(process.argv.includes("--compare")){
 const review=new Function(read("review/checker.js")+";return review;")();
 const actual=review(JSON.parse(read("review/input.json")),H,U);
 if(JSON.stringify(actual,null,2)+"\n"!==read("review/report.json"))throw Error("Saved report differs");
 process.stdout.write(JSON.stringify({status:actual.status,summary:actual.summary},null,2)+"\n");
}else{
 process.stdout.write(JSON.stringify({status:"SAVED_ARTIFACT_VERIFICATION_ONLY",savedStatus:saved.status,comparisonExecuted:false},null,2)+"\n");
}
