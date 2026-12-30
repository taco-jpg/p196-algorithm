import fs from "node:fs";
const read=p=>fs.readFileSync(new URL(p,import.meta.url),"utf8");
for(const[dir,fn]of[["Physical","buildAdditivePhysicalEndpointWithImports"],["Canonical","buildAdditivePhysicalEndpoint"]]){
 const f=new Function(read(dir+"/build.js")+";return "+fn+";")(),inp=JSON.parse(read(dir+"/BUILD_INPUT.json")),a=f(inp),b=f(inp);
 if(JSON.stringify(a)!==JSON.stringify(b))throw Error(dir+" builds differ");
 for(const[k,p]of[["source","Source.lean.txt"],["audit","ImportedAudit.lean.txt"],["metadata","ENDPOINTS.json"]])if(a[k]!==read(dir+"/"+p))throw Error(dir+" "+k+" mismatch");
}
const f=new Function(read("ConsumerAuthor/review.js")+";return reviewOneFourFiveFourteenConsumers;")(),inp=JSON.parse(read("ConsumerAuthor/INPUTS.json")),a=f(inp),b=f(inp),out=JSON.stringify(a,null,2)+"\n";
if(out!==JSON.stringify(b,null,2)+"\n"||out!==read("ConsumerAuthor/REPORT.json"))throw Error("whole review mismatch");
fs.writeFileSync(new URL("CONSUMER_REPLAY.json",import.meta.url),out);
console.log(JSON.stringify({status:a.status,checks:a.check_count,findings:a.findings.length,native:0}));
