"use strict";
const fs=require("node:fs"),path=require("node:path");
const {H}=require("./hash_runtime.cjs");
const {checkAuthor}=require("./check_author.cjs");
function run(base=__dirname){
 const read=name=>fs.readFileSync(path.join(base,name),"utf8");
 const pins=JSON.parse(read("REPRODUCTION_INPUTS.json")),artifacts=[];
 for(const row of pins.artifacts){const got=H(read(row.file));if(JSON.stringify(got)!==JSON.stringify(row.pin))throw Error("Returned artifact mismatch: "+row.file);artifacts.push({file:row.file,pin:got,pass:true});}
 const result=checkAuthor(JSON.parse(read("AUTHOR_INPUTS.json"))),expected=JSON.parse(read("AUTHOR_CHECKS.json"));
 if(JSON.stringify(result)!==JSON.stringify(expected)||result.checks_failed!==0)throw Error("Current returned author result mismatch");
 return{schema:"p196-task40-returned-current-author-v1",checks_passed:result.checks_passed,checks_failed:result.checks_failed,source_checks:result.source.checks_passed,binding_checks:result.binding.checks_passed,artifact_checks:artifacts.length,artifacts,result_equal:true,old_mathematical_suites:0,native_processes:0,original_requests:0,parser_invocations:0};
}
if(require.main===module)process.stdout.write(JSON.stringify(run(),null,2)+"\n");
module.exports={run};
