import fs from "node:fs";
const read=p=>fs.readFileSync(new URL(p,import.meta.url),"utf8");
const f=new Function(read("review_three_zero_backs18.js")+";return reviewThreeZeroBacks18;")();
const x=JSON.parse(read("INPUTS.json")),a=f(x),b=f(x),out=JSON.stringify(a,null,2)+"\n";
if(out!==JSON.stringify(b,null,2)+"\n"||out!==read("REPORT.json"))throw Error("whole report mismatch");
fs.writeFileSync(new URL("REPLAY.json",import.meta.url),out);
console.log(JSON.stringify({status:a.status,checks:a.check_count,findings:a.findings.length,native:0}));
