import fs from "node:fs";
const read=p=>fs.readFileSync(new URL(p,import.meta.url),"utf8");
const f=new Function(read("review_double_small18.js")+";return reviewDoubleSmall18;")();
const input=JSON.parse(read("INPUTS.json")),a=f(input),b=f(input);
const output=JSON.stringify(a,null,2)+"\n";
if(output!==JSON.stringify(b,null,2)+"\n"||output!==read("REPORT.json"))throw Error("whole report mismatch");
fs.writeFileSync(new URL("REPLAY.json",import.meta.url),output);
console.log(JSON.stringify({status:a.status,checks:a.check_count,findings:a.findings.length,native_calls:0}));
