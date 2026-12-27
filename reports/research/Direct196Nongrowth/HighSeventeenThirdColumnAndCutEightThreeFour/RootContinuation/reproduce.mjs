import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
const root=path.dirname(fileURLToPath(import.meta.url));
const read=p=>fs.readFileSync(path.join(root,p),"utf8");
const jobs=[
 ["Leaf26/build_source.js","buildActualPortModule","Leaf26/BUILD_INPUTS.json","Leaf26"],
 ["build_additive.js","buildAdditivePhysicalEndpoint","InitialGrowth/BUILD_INPUTS.json","InitialGrowth"],
 ["build_additive.js","buildAdditivePhysicalEndpoint","InitialActual/BUILD_INPUTS.json","InitialActual"],
 ["build_additive_imports.js","buildAdditivePhysicalEndpointWithImports","NextActual/BUILD_INPUTS.json","NextActual"],
 ["build_additive.js","buildAdditivePhysicalEndpoint","MatchedThird/BUILD_INPUTS.json","MatchedThird"]
];
for(const[code,fn,input,dir]of jobs){
 const out=new Function(read(code)+"return "+fn+";")()(JSON.parse(read(input)));
 for(const[k,file]of[["source","Source.lean.txt"],["audit","ImportedAudit.lean.txt"],["metadata","ENDPOINTS.json"]])
  if(out[k]!==read(dir+"/"+file))throw Error("Whole construction mismatch "+dir+"/"+file);
}
for(const[code,fn,input,expected]of[
 ["author_review.js","reviewHigh17ThirdContinuation","AUTHOR_INPUTS.json","AUTHOR_REVIEW.json"],
 ["Leaf26/author_review.js","reviewTripleNineSmallFollowing","Leaf26/AUTHOR_INPUTS.json","Leaf26/AUTHOR_REVIEW.json"]]){
 const report=new Function(read(code)+"return "+fn+";")()(JSON.parse(read(input)));
 if(JSON.stringify(report,null,2)+"\n"!==read(expected))throw Error("Whole author report mismatch "+expected);
}
console.log("PASS: exact source construction and complete author reports; NO Lean compilation");
