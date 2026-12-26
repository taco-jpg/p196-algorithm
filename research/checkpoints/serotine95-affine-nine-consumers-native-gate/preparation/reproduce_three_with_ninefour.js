#!/usr/bin/env node
"use strict";
const fs=require("fs"),path=require("path");
const base=__dirname;
const read=n=>fs.readFileSync(path.join(base,n),"utf8");
const input=JSON.parse(read("THREE_WITH_NINEFOUR_INPUTS.json"));
const metadata=JSON.parse(read("THREE_WITH_NINEFOUR_METADATA.json"));
const digests=Function(read("streaming_digests.js")+";return makeStreamingDigests();")();
const hashText=Function("D",read("hash_text.js")+";return hashText;")(digests);
const regions=Function(read("python_regions.js")+";return pythonRegions;")();
const build=Function(read("build_three_with_ninefour.js")+";return buildNextThree;")();
const verifyMetadata=Function(read("verify_metadata_bindings.js")+";return verifyMetadataBindings;")();
const result=build(input,hashText,regions);
const checks=[...result.checks,...verifyMetadata(input,metadata,result)];
const expected=JSON.parse(fs.readFileSync(path.join(base,"..","AUTHOR_CHECKS.json"),"utf8"));
if(JSON.stringify(checks)!==JSON.stringify(expected.checks))throw Error("check transcript mismatch");
for(const [name,content] of Object.entries(result.files)){
 if(["scope.json","CONTROL_REVIEW_CONTRACT.json","READINESS.json"].includes(name))continue;
 const actual=fs.readFileSync(path.join(base,"..",name),"utf8");
 if(actual!==content)throw Error("generated file differs: "+name);
}
for(const p of ["scope.json","CONTROL_REVIEW_CONTRACT.json","READINESS.json"]){
 const actual=JSON.parse(fs.readFileSync(path.join(base,"..",p),"utf8")),draft=JSON.parse(result.files[p]);
 for(const k of (p==="scope.json"?["source_commit"]:p==="CONTROL_REVIEW_CONTRACT.json"?["reviewed_commit","source_snapshot"]:["source_snapshot"])) actual[k]=null;
 if(JSON.stringify(actual)!==JSON.stringify(draft))throw Error("documentary binding differs: "+p);
}
console.log(JSON.stringify({status:"PASS",checks:checks.length,failures:checks.filter(c=>!c.pass).length,descriptor_sha256:result.descriptorSHA,production_invocations:0}));

