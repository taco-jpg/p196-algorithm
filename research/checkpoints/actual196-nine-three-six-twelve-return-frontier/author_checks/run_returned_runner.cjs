"use strict";
function runReturned(files){
  const hm={exports:{}};new Function("module",files["hash_runtime.cjs"])(hm);const H=hm.exports.H;
  const pins=JSON.parse(files["RUNNER_INPUT_PINS.json"]);const artifact_checks=[];
  for(const [name,pin] of Object.entries(pins)){const actual=H(files[name]);artifact_checks.push({name,passed:JSON.stringify(actual)===JSON.stringify(pin),actual});}
  if(artifact_checks.some(x=>!x.passed))throw Error("returned artifact pin mismatch");
  const cm={exports:{}};new Function("module",files["check_source.cjs"])(cm);
  const result=cm.exports.checkSource(JSON.parse(files["INPUTS.json"]),H);
  return {source:result,artifact_checks,artifact_passed:artifact_checks.length,artifact_failed:0,parser_invocations:0,native_invocations:0,diagnostic_reruns:0};
}
module.exports={runReturned};
