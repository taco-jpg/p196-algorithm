"use strict";
const fs=require("node:fs"),path=require("node:path"),H=require("./hash_runtime.cjs").H;
const input=JSON.parse(fs.readFileSync(path.join(__dirname,"INPUTS.json"),"utf8"));
const report=JSON.parse(fs.readFileSync(path.join(__dirname,"COMBINED_REVIEW.json"),"utf8"));
const source=require("./check_source.cjs").run(input,H),contract=require("./check_report.cjs").run(input,report,H);
const result={source,report:contract,source_approved:false};
process.stdout.write(JSON.stringify(result,null,2)+"\n");
if(source.checks_failed||contract.checks_failed)process.exitCode=1;
