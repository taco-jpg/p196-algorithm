"use strict";
const fs=require("node:fs");
const path=require("node:path");
const read=n=>fs.readFileSync(path.join(__dirname,n),"utf8");
const build=new Function(read("BUILD.js")+"return build;")();
const bi=JSON.parse(read("BUILD_INPUT.json"));
const b1=build(bi),b2=build(bi);
if(JSON.stringify(b1)!==JSON.stringify(b2))throw Error("Build outputs differ");
for(const[k,n]of Object.entries({source:"SevenFourTwelveObstruction.lean",audit:"SevenFourTwelveObstructionAudit.lean",metadata:"ENDPOINTS.json"}))
  if(b1[k]!==read(n))throw Error("Build mismatch "+n);
const check=new Function(read("AUTHOR.js")+"return check;")();
const ai=JSON.parse(read("AUTHOR_INPUT.json"));
const r1=check(ai),r2=check(ai);
if(r1!==r2||r1!==read("AUTHOR_REPORT.json"))throw Error("Whole author report mismatch");
const r=JSON.parse(r1);
console.log(JSON.stringify({status:r.status,checks:r.check_count,implications:r.new_implications,
  negated_clause_runs:r.negated_clause_runs,public_arities:r.public_arities,
  whole_builds_identical:true,whole_reports_identical:true,native_calls:0,parent_suite_replays:0}));
