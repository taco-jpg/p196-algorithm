import {readFileSync} from "node:fs";
const read=p=>readFileSync(new URL(p,import.meta.url),"utf8");
const input=JSON.parse(read("INPUTS.json"));
const checker=read("independent_review.js");
const report=new Function(checker)()(input);
const raw=JSON.stringify(report,null,2)+"\n";
if(raw!==read("INDEPENDENT_REVIEW.json"))throw Error("Whole independent report differs");
process.stdout.write(JSON.stringify({status:report.status,checks:report.passed,findings:report.findings_count,whole_report_exact:true,native:0})+"\n");
