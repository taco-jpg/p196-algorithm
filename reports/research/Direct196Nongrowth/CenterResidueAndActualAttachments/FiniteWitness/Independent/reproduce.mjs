import fs from "node:fs";
import path from "node:path";
const root=path.resolve(process.argv[2]||"."),out=path.resolve(process.argv[3]||path.join(root,"reproduced"));
const recipe=JSON.parse(fs.readFileSync(path.join(root,"REPRODUCTION.json"),"utf8"));
const code=fs.readFileSync(path.join(root,"independent_review.js"),"utf8");
const inputRaw=fs.readFileSync(path.join(root,"INPUTS.json"),"utf8");
const {review,H,U}=new Function(code+"return {review,H,U};")();
function exact(raw,want,label){const p=H.textPin(raw);for(const k of["bytes","sha256","git_blob"])if(p[k]!==want[k])throw Error(label+" "+k);}
exact(code,recipe.checker,"checker");exact(inputRaw,recipe.complete_input,"input");
const raw1=U.json(review(JSON.parse(inputRaw)));
const raw2=U.json(review(JSON.parse(inputRaw)));
if(raw1!==raw2)throw Error("Two complete independent review reports differ");
exact(raw1,recipe.report,"report");
fs.mkdirSync(out,{recursive:true});
for(const name of["REVIEW_EXECUTION_1.json","REVIEW_EXECUTION_2.json"]){const p=path.join(out,name);fs.writeFileSync(p,raw1,"utf8");if(fs.readFileSync(p,"utf8")!==raw1)throw Error("whole output readback");}
const report=JSON.parse(raw1);
process.stdout.write(JSON.stringify({status:report.status,checks:report.passed,findings:report.findings_count,report:H.textPin(raw1),whole_reports_identical:true,native:0})+"\n");
