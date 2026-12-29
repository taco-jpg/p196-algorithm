"use strict";
function runReturned(files){
  const needed=["INPUTS.json","check_source.cjs","hash_runtime.cjs","RUNNER_INPUT_PINS.json","CHECKS.json"];
  for(const n of needed)if(typeof files[n]!=="string")throw Error("Missing complete file "+n);
  const hm={exports:{}};new Function("module",files["hash_runtime.cjs"])(hm);
  const H=hm.exports.H,pins=JSON.parse(files["RUNNER_INPUT_PINS.json"]),artifactChecks=[];
  for(const [name,pin]of Object.entries(pins)){const actual=H(files[name]);artifactChecks.push({name,passed:JSON.stringify(actual)===JSON.stringify(pin),actual});}
  if(artifactChecks.some(x=>!x.passed))throw Error("Returned artifact pin mismatch");
  const cm={exports:{}};new Function("module",files["check_source.cjs"])(cm);
  const result=cm.exports.checkSource(JSON.parse(files["INPUTS.json"]),H);
  const expected=JSON.parse(files["CHECKS.json"]),exact=JSON.stringify(result)===JSON.stringify(expected);
  if(!exact||result.failed)throw Error("Returned current author result mismatch");
  return{schema:"p196-whole-returned-source-author-reproduction-v1",status:"RETURNED_CURRENT_SOURCE_CHECKS_PASS_NATIVE_PENDING",result,artifact_checks:artifactChecks,artifact_checks_passed:artifactChecks.length,artifact_checks_failed:0,complete_result_matches:true,lean_calls:0,diagnostic_executions:0};
}
module.exports={runReturned};
if(typeof require==="function"&&typeof process!=="undefined"&&require.main===module){
  const fs=require("node:fs"),path=require("node:path"),names=["INPUTS.json","check_source.cjs","hash_runtime.cjs","RUNNER_INPUT_PINS.json","CHECKS.json"];
  const files=Object.fromEntries(names.map(n=>[n,fs.readFileSync(path.join(__dirname,n),"utf8")]));
  process.stdout.write(JSON.stringify(runReturned(files),null,2)+"\n");
}
