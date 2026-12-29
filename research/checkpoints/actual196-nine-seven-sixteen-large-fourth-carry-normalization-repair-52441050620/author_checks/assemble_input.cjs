"use strict";
const {H}=require("./hash_runtime.cjs");
function assemble(manifest,readText){
 const I={core_files:{},metadata:{}},checks=[];
 for(const r of manifest.references){const body=readText(r.file),h=H(body),ok=h.bytes===r.pin.bytes&&h.sha256===r.pin.sha256&&h.git_blob===r.pin.git_blob;checks.push({name:"input/"+r.group+"/"+r.key,pass:ok});if(!ok)throw Error("input pin mismatch "+r.file);if(r.group==="root")I[r.key]=body;else I[r.group][r.key]=body;}
 if(checks.length!==manifest.complete_reference_count)throw Error("input count mismatch");
 return{input:I,checks};
}
module.exports={assemble};
