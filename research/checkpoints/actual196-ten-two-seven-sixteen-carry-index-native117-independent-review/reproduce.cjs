"use strict";
const fs=require("fs"), path=require("path");
const {H}=require("./hash_runtime.cjs");
function run(readText=(name)=>fs.readFileSync(path.join(__dirname,name),"utf8")){
 const manifest=JSON.parse(readText("INPUTS_MANIFEST.json"));
 const artifact_checks=[],assert=(id,pass)=>{artifact_checks.push({id,pass:!!pass});if(!pass)throw Error(id);};
 const pin=(s,p)=>{const h=H(s);return h.bytes===p.bytes&&h.sha256===p.sha256&&h.git_blob===p.git_blob;};
 for(const item of manifest.programs)assert("program:"+item.path,pin(readText(item.path),item));
 let serialized="";
 for(let i=0;i<manifest.parts.length;i++){
   const item=manifest.parts[i], raw=readText(item.path);
   assert("part-pin:"+item.path,pin(raw,item));
   const part=JSON.parse(raw);
   assert("part-order:"+item.path,part.index===i+1&&part.total===manifest.parts.length);
   serialized+=part.data;
 }
 assert("assembled-characters",serialized.length===manifest.assembled_characters);
 const input=JSON.parse(serialized);
 assert("complete-ref-count",input.refs.length===manifest.complete_ordinary_references);
 assert("complete-ref-bytes",input.refs.reduce((n,r)=>n+r.pin.bytes,0)===manifest.complete_ordinary_bytes);
 const source=require("./check_source.cjs")(input,H);
 const report=JSON.parse(readText("COMBINED_REVIEW.json"));
 const contract=require("./check_report.cjs")(input,report,source);
 return {schema:"p196-portable-current-review-reproduction-v1",source,contract,artifact_checks,
   summary:{source_passed:source.checks_passed,source_failed:source.checks_failed,
      report_passed:contract.checks_passed,report_failed:contract.checks_failed,
      artifact_passed:artifact_checks.filter(x=>x.pass).length,artifact_failed:artifact_checks.filter(x=>!x.pass).length,
      candidate_program_executions:0,diagnostic_executions:0,lean_or_native_invocations:0}};
}
module.exports={run};
if(require.main===module){const result=run();process.stdout.write(JSON.stringify(result,null,2)+"\n");if(result.summary.source_failed||result.summary.report_failed)process.exitCode=1;}
