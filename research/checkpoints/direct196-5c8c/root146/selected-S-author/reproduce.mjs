import fs from "node:fs";
import path from "node:path";
const root=process.argv[2]||".";
const read=p=>fs.readFileSync(path.join(root,p),"utf8");
const S=JSON.parse(read("checks/source_input_manifest.json"));
const A=Object.fromEntries(S.inputs.map(x=>[x.key,read("inputs/source/"+x.key+".txt")]));
A.pins=S.pins;
const sourceResult=new Function(read("checks/source_author.function.js"))()(A);
const P=JSON.parse(read("checks/plan_input_manifest.json"));
const B=Object.fromEntries(Object.keys(P.inputs).map(k=>[k,read("inputs/plan/"+k+".txt")]));
const planResult=new Function(read("checks/plan_author.function.js"))()(B);
fs.writeFileSync(path.join(root,"reproduced_source_checks.json"),JSON.stringify(sourceResult,null,2)+"\n");
fs.writeFileSync(path.join(root,"reproduced_plan_checks.json"),JSON.stringify(planResult,null,2)+"\n");
console.log(JSON.stringify({source:{passed:sourceResult.passed,failed:sourceResult.failed},plan:{passed:planResult.pass_count,failed:planResult.fail_count}},null,2));
process.exitCode=(sourceResult.failed||planResult.fail_count)?1:0;

