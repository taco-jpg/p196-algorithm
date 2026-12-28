const fs=require("node:fs");
const code=fs.readFileSync("AMEND.js","utf8");
const input=JSON.parse(fs.readFileSync("AMEND_INPUT.json","utf8"));
const amend=new Function(code+";return amend;")();
const one=amend(input),two=amend(input);
if(JSON.stringify(one)!==JSON.stringify(two))throw Error("Whole replay mismatch");
const report=JSON.stringify(one.report,null,2)+"\n";
if(report!==fs.readFileSync("REPORT.json","utf8"))throw Error("Frozen report mismatch");
for(const [key,path] of Object.entries({source:"SevenFourTwelveObstruction.lean",audit:"SevenFourTwelveObstructionAudit.lean",metadata:"ENDPOINTS.json",builder:"BUILD.js",delta:"DELTA.json"})){
 if(one.outputs[key]!==fs.readFileSync(path,"utf8"))throw Error("Frozen output mismatch "+path);
}
process.stdout.write(report);
