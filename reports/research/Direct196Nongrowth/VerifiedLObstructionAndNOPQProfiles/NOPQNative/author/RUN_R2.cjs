const fs=require("fs");const path=require("path");const root="/workspace/scratch/p196-388-NOPQ-compatibility-native-v111/author";
const code=fs.readFileSync(path.join(root,"CHECKER_R2.js"),"utf8");const input=JSON.parse(fs.readFileSync(path.join(root,"INPUT.json"),"utf8"));
const start=Date.now();let report;
try{report=new Function("return ("+code+")")()(input);}catch(e){report={schema:"support388-NOPQ-author-execution-error-v1",status:"EXECUTION_ERROR",error:String(e)};}
const raw=JSON.stringify(report,null,2)+"\n";fs.writeFileSync(path.join(root,"REPORT_R2.json"),raw,{flag:"wx"});
const receipt={schema:"support388-NOPQ-author-execution-v1",checker:"CHECKER_R2.js",input:"INPUT.json",report:"REPORT_R2.json",wall_milliseconds:Date.now()-start,status:report.status,source_mutations:0,native_processes:0};fs.writeFileSync(path.join(root,"EXECUTION_R2.json"),JSON.stringify(receipt,null,2)+"\n",{flag:"wx"});
console.log(JSON.stringify({status:report.status,checks:report.checks,findings:report.findings_count,error:report.error,last:report.records?.at(-1)}));
