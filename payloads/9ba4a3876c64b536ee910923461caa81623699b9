const fs=require("node:fs");
const code=fs.readFileSync("BUILD.js","utf8");
const input=fs.readFileSync("INPUT.json","utf8");
const a=new Function("input",code)(input),b=new Function("input",code)(input);
if(a!==b)throw new Error("metadata build mismatch");
const r=JSON.parse(a);
for(const[n,v]of Object.entries(r.outputs))if(fs.readFileSync(n,"utf8")!==v)throw new Error("output mismatch "+n);
if(fs.readFileSync("REPORT.json","utf8")!==JSON.stringify(r.report,null,2)+"\n")throw new Error("report mismatch");
process.stdout.write(JSON.stringify(r.report,null,2)+"\n");
