import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
const root=path.dirname(fileURLToPath(import.meta.url)),read=p=>fs.readFileSync(path.join(root,p),"utf8");
const jobs=[
  {
    "dir": "Point32",
    "code": "build_core.js",
    "fn": "buildActualPortModule"
  },
  {
    "dir": "PhysicalS11",
    "code": "build_additive_imports.js",
    "fn": "buildAdditivePhysicalEndpointWithImports"
  },
  {
    "dir": "ActualS11",
    "code": "build_additive.js",
    "fn": "buildAdditivePhysicalEndpoint"
  },
  {
    "dir": "Point15",
    "code": "build_additive.js",
    "fn": "buildAdditivePhysicalEndpoint"
  },
  {
    "dir": "Point19",
    "code": "build_additive.js",
    "fn": "buildAdditivePhysicalEndpoint"
  },
  {
    "dir": "PhysicalF12",
    "code": "build_additive.js",
    "fn": "buildAdditivePhysicalEndpoint"
  },
  {
    "dir": "ActualF12",
    "code": "build_additive.js",
    "fn": "buildAdditivePhysicalEndpoint"
  }
];
for(const {dir,code,fn}of jobs){
 const out=new Function(read(code)+"return "+fn+";")()(JSON.parse(read(dir+"/BUILD_INPUTS.json")));
 for(const[k,file]of[["source","Source.lean.txt"],["audit","ImportedAudit.lean.txt"],["metadata","ENDPOINTS.json"]])
  if(out[k]!==read(dir+"/"+file))throw Error("Whole construction mismatch "+dir+"/"+file);
}
for(const[dir,fn]of[["S11Author","reviewHigh17S11"],["F12Author","reviewHigh17Twelfth"]]){
 const out=new Function(read(dir+"/author_review.js")+"return "+fn+";")()(JSON.parse(read(dir+"/INPUTS.json")));
 if(JSON.stringify(out,null,2)+"\n"!==read(dir+"/REPORT.json"))throw Error("Whole author report mismatch "+dir);
}
console.log("PASS: seven exact source constructions and both complete author reports; NO Lean compilation");
