"use strict";
const fs=require("fs"),path=require("path"),crypto=require("crypto");
const root=__dirname;
const code=fs.readFileSync(path.join(root,"CHECK.js"),"utf8");
const input=JSON.parse(fs.readFileSync(path.join(root,"INPUTS.json"),"utf8"));
const result=new Function(code+";return run;")()(input);
const report=JSON.stringify(result.report,null,2)+"\n";
if(report!==fs.readFileSync(path.join(root,"REPORT.json"),"utf8"))throw Error("whole report differs");
for(const [name,text] of Object.entries(result.files)){
  if(text!==fs.readFileSync(path.join(root,"..",name),"utf8"))throw Error("output differs: "+name);
}
process.stdout.write(JSON.stringify({status:"PASS",checks:result.report.checks_passed,findings:result.report.findings_count,outputs:Object.keys(result.files).length,report_sha256:crypto.createHash("sha256").update(report).digest("hex"),native_runs:0})+"\n");
