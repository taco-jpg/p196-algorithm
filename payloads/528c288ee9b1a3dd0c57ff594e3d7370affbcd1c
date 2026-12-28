import fs from "node:fs";
const base=process.argv[2]||".";
const code=fs.readFileSync(base+"/BUILD_HANDOFF.js","utf8");
const input=JSON.parse(fs.readFileSync(base+"/INPUTS.json","utf8"));
const result=new Function("input",code)(input);
for(const [key,name]of Object.entries({handoff:"INACTIVE_NATIVE_HANDOFF.json",report:"REPORT.json"})){
 if(result[key]!==fs.readFileSync(base+"/"+name,"utf8"))throw new Error("Whole output mismatch: "+name);
}
process.stdout.write(JSON.stringify({checks:JSON.parse(result.report).checks,findings:JSON.parse(result.report).findings,whole_outputs_identical:true,native:0})+"\n");
