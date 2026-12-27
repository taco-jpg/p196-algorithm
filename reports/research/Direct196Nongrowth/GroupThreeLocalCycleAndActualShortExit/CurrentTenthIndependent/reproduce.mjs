import fs from "node:fs";
import path from "node:path";
const dir=path.resolve(process.argv[2]||".");
const code=fs.readFileSync(path.join(dir,"independent_review.js"),"utf8");
const raw=fs.readFileSync(path.join(dir,"INPUTS.json"),"utf8");
const recipe=JSON.parse(fs.readFileSync(path.join(dir,"REPRODUCTION.json"),"utf8"));
const api=new Function(code+"\nreturn {independentReview,H,U};")();
for(const [name,value]of [["checker",code],["complete_input",raw]]){
 const p=api.H.textPin(value),want=recipe[name];
 if(p.bytes!==want.bytes||p.sha256!==want.sha256||p.git_blob!==want.git_blob)throw Error(name+" identity");
}
const report=api.U.json(api.independentReview(JSON.parse(raw))),p=api.H.textPin(report);
if(p.bytes!==recipe.report.bytes||p.sha256!==recipe.report.sha256||p.git_blob!==recipe.report.git_blob)
 throw Error("whole report identity");
fs.writeFileSync(path.join(dir,"REPLAYED_REVIEW.json"),report,"utf8");
if(fs.readFileSync(path.join(dir,"REPLAYED_REVIEW.json"),"utf8")!==report)throw Error("report readback");
process.stdout.write(JSON.stringify({status:"PASS_SOURCE_ONLY",report:p,passed:127,findings:18,native:0})+"\n");
