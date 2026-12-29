"use strict";
const fs=require("fs"),path=require("path"),cp=require("child_process");
const dir=__dirname,manifest=JSON.parse(fs.readFileSync(path.join(dir,"INPUT_REFERENCES.json"),"utf8"));
const input={files:{},baseline:{},refs:{},metadata:JSON.parse(fs.readFileSync(path.join(dir,"ACTUAL_GIT_METADATA.json"),"utf8")),references:manifest.references};
const {H}=require("./hash_runtime.cjs"),serde=require("./serialization.cjs");
for(const e of manifest.references){
 const got=cp.spawnSync("git",["show",e.commit+":"+e.path],{encoding:"utf8",maxBuffer:8*1024*1024});
 if(got.status!==0)throw Error("Missing exact ordinary Git input "+e.commit+":"+e.path+"; obtain the referenced commit first.");
 const p=H(got.stdout);
 if(JSON.stringify(p)!==JSON.stringify(e.pin)||p.git_blob!==e.actual_blob)throw Error("Exact input pin failed: "+e.key);
 (e.kind==="current"?input.files:e.kind==="baseline"?input.baseline:input.refs)[e.key]=got.stdout;
}
const result=require("./check_current.cjs").verify(input,H,serde);
process.stdout.write(JSON.stringify(result,null,2)+"\n");
if(result.checks_failed!==0)process.exitCode=1;
