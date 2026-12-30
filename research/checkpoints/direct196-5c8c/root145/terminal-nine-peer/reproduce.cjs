"use strict";
const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto");
const {reviewTerminalNine}=require("./review.js");
const inputs=JSON.parse(fs.readFileSync(path.join(__dirname,"complete_inputs.json"),"utf8"));
function pin(text){
 const bytes=Buffer.from(text,"utf8");
 return {bytes:bytes.length,sha256:crypto.createHash("sha256").update(bytes).digest("hex"),
  git_blob:crypto.createHash("sha1").update(Buffer.concat([Buffer.from("blob "+bytes.length+"\0"),bytes])).digest("hex")};
}
const result=reviewTerminalNine(inputs,pin);
const actual=JSON.stringify(result,null,2)+"\n";
const expected=fs.readFileSync(path.join(__dirname,"actual_checks.json"),"utf8");
if(actual!==expected)throw Error("Full static result differs from the sealed original execution.");
if(result.failed!==0)throw Error("Static source review has findings.");
process.stdout.write(JSON.stringify({status:result.status,passed:result.passed,failed:result.failed,layer_counts:result.independent_layers.counts,native_actions:0})+"\n");
