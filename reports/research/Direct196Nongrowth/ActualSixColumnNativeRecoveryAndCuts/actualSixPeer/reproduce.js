// Materialize the files listed in COMPLETE.json first.
// This script reproduces only the saved continuation, reusing the exact77-check checkpoint.
const fs = require("fs");
const path = require("path");
const base = process.argv[2] || __dirname;
const read = p => fs.readFileSync(path.join(base,p),"utf8");
const manifest=JSON.parse(read("INPUT_PARTS.json"));
const input=JSON.parse(manifest.parts.sort((a,b)=>a.order-b.order).map(p=>read(p.path)).join(""));
const previous=JSON.parse(read("history/REPORT_FAILURE_R0.json"));
const code=read("resume_after77.js");
const report=new Function("input","previous",code+";return review(input,previous);")(input,previous);
const output=JSON.stringify(report,null,2);
if(output!==read("REPORT.json"))throw Error("Complete selected report differs");
process.stdout.write(output);
