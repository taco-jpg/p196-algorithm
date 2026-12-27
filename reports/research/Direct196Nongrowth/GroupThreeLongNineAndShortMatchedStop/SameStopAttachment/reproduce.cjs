"use strict";
const fs=require("node:fs");
const path=require("node:path");
const [mode,programPath,inputPath,outDir]=process.argv.slice(2);
if(mode!=="build"&&mode!=="review")throw Error("mode must be build or review");
const program=fs.readFileSync(programPath,"utf8");
const input=JSON.parse(fs.readFileSync(inputPath,"utf8"));
const fn=new Function(program+";return "+mode+";")();
const result=fn(input);
if(mode==="review"){
  process.stdout.write(JSON.stringify(result,null,2)+"\n");
}else{
  if(!outDir)throw Error("build requires an output directory");
  fs.mkdirSync(outDir,{recursive:true});
  const names={source:"ActualElevenOlderThirdShortMatchedStop.lean.txt",audit:"ImportedAudit.lean.txt",endpoints:"ENDPOINTS.json",delta:"EXACT_TYPE_DELTA.json",note:"NOTE.md"};
  for(const [key,value] of Object.entries(result))fs.writeFileSync(path.join(outDir,names[key]),value.raw);
  process.stdout.write(JSON.stringify(Object.fromEntries(Object.entries(result).map(([key,value])=>[key,value.pin])),null,2)+"\n");
}
