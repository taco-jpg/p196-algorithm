import fs from "node:fs";
import path from "node:path";
const dir=process.argv[2]||".";
const input=JSON.parse(fs.readFileSync(path.join(dir,"INPUTS.json"),"utf8"));
const checker=fs.readFileSync(path.join(dir,"CHECKER.js"),"utf8");
const actual=new Function(checker)()(input);
const raw=JSON.stringify(actual,null,2)+"\n";
if(raw!==fs.readFileSync(path.join(dir,"INDEPENDENT_REPORT.json"),"utf8"))throw new Error("Whole independent report differs");
console.log(JSON.stringify({status:actual.status,passed:actual.passed,findings:actual.findings.length,native:0}));
