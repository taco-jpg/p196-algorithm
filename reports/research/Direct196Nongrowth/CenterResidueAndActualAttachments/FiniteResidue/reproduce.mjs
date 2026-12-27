import fs from "node:fs";
const dir=process.argv[2]||".",input=JSON.parse(fs.readFileSync(dir+"/INPUTS.json","utf8")),code=fs.readFileSync(dir+"/CHECK.js","utf8");
const output=new Function("input",code)(input),raw=JSON.stringify(output,null,2)+"\n",expected=fs.readFileSync(dir+"/REPORT.json","utf8");
if(raw!==expected)throw Error("whole report mismatch");
process.stdout.write(JSON.stringify({status:"PASS_SOURCE_ONLY",checks:output.passed,findings:output.findings_count,native:0})+"\n");
