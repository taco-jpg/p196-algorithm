import fs from "node:fs";
const read=p=>fs.readFileSync(p,"utf8");
const input=JSON.parse(read("INPUT.json"));
if(input.source.raw!==read("Source.lean.txt")||input.audit.raw!==read("ImportedAudit.lean.txt"))throw Error("source/audit mismatch");
const fn=new Function(read("author_review.js")+"return review;")();
const a=JSON.stringify(fn(input),null,2)+"\n",b=JSON.stringify(fn(input),null,2)+"\n";
if(a!==b||a!==read("AUTHOR_REPORT.json"))throw Error("review differs");
console.log("Exact bit-split source repair checked; Lean continuation required under retained debit.");
