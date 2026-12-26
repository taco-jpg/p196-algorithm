import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
import {execFileSync} from "node:child_process";
const here=path.dirname(fileURLToPath(import.meta.url));
const text=n=>fs.readFileSync(path.join(here,n),"utf8");
const json=n=>JSON.parse(text(n));
const utils=text("evidence_utilities.js");
const U=new Function(utils+"\nreturn makeEvidenceUtilities;")()();
const G=new Function(utils+"\nreturn defsGitBlob;")();
const P=new Function(text("python_regions.js")+";return pythonRegions;")();
const coreReview=new Function(text("review_core.js")+";return reviewRepairThreeCore;")();
const finalReview=new Function(text("review_final.js")+";return reviewRepairThreeFinal;")();
const build=new Function(text("reconstruct_inputs.js")+";return reconstructRepairThreeInputs;")();
const repository=process.argv[2]||process.cwd(),cache=new Map();
const read=r=>{
  const key=r.commit+":"+r.path;
  if(!cache.has(key)){
    const content=execFileSync("git",["-C",repository,"show",key],{encoding:"utf8",maxBuffer:64*1024*1024});
    const bytes=U.utf8encode(content);
    if(bytes.length!==r.bytes||U.sha256(bytes)!==r.sha256||G(bytes,U)!==r.git_blob)throw Error("Immutable input mismatch: "+key);
    cache.set(key,content);
  }
  return cache.get(key);
};
const i=build(json("REVIEW_METADATA.json"),json("INPUT_REFERENCES.json"),read);
const c=coreReview(i.core,U,G,P),f=finalReview(i.final,U,G);
if(JSON.stringify(c)!==JSON.stringify(json("CORE_REVIEW.json")))throw Error("Core report mismatch");
if(JSON.stringify(f)!==JSON.stringify(json("FINAL_REVIEW.json")))throw Error("Final report mismatch");
if(c.checks_failed||f.checks_failed)throw Error("A control source check failed");
console.log(JSON.stringify({status:"PASS",current_checks:c.checks_passed+f.checks_passed,failures:0,immutable_inputs:cache.size,lean_or_native_executions:0},null,2));
