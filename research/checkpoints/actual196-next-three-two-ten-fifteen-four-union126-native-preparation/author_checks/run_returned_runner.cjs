"use strict";
const {H}=require("./hash_runtime.cjs");
const check=require("./check_source.cjs");
module.exports=function run(read){
 const manifest=JSON.parse(read("INPUTS.json")),texts={},referenceMap=new Map(manifest.references.map(x=>[x.key,x]));
 if(referenceMap.size!==manifest.reference_count)throw Error("Duplicate input reference");
 let inputChecks=0;
 for(const partPin of manifest.parts){
  if(!/^INPUTS\.part[0-9]+\.json$/.test(partPin.file))throw Error("Unsafe part path");
  const raw=read(partPin.file),pin=H(raw);
  if(pin.bytes!==partPin.bytes||pin.sha256!==partPin.sha256||pin.git_blob!==partPin.git_blob)throw Error("Input part pin");
  inputChecks++;
  const part=JSON.parse(raw);
  for(const segment of part.segments){
   if(!referenceMap.has(segment.key)||typeof segment.text!=="string"||segment.offset!==(texts[segment.key]||"").length)throw Error("Input segment order");
   texts[segment.key]=(texts[segment.key]||"")+segment.text;
  }
 }
 if(Object.keys(texts).length!==manifest.reference_count)throw Error("Incomplete input package");
 for(const ref of manifest.references){const pin=H(texts[ref.key]);if(pin.bytes!==ref.bytes||pin.sha256!==ref.sha256||pin.git_blob!==ref.git_blob)throw Error("Whole reference pin "+ref.key);inputChecks++;}
 const result=check({texts,constants:manifest.constants});
 return {schema:"p196-current-author-returned-reproduction-v1",status:result.status,source_commit:manifest.constants.source,binding_commit:manifest.constants.binding,reference_count:manifest.reference_count,reference_bytes:manifest.complete_reference_bytes,input_checks_passed:inputChecks,source_checks_passed:result.checks_passed,checks_passed:inputChecks+result.checks_passed,checks_failed:result.checks_failed,failures:result.checks.filter(x=>!x.passed),source_result:result,original_requests:0,native_processes:0};
};
