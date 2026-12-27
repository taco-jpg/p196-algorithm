#!/usr/bin/env node
"use strict";
const fs=require("node:fs"),path=require("node:path");
const own=__dirname,packet=path.resolve(process.argv[2]||""),output=process.argv[3];
if(!process.argv[2]||!output)throw Error("Usage: node REPRODUCE_REVIEW.cjs CURRENT_PACKET OUTPUT_JSON");
function read(p){const s=fs.lstatSync(p);if(!s.isFile()||s.isSymbolicLink())throw Error("Not a regular DATA input: "+p);return fs.readFileSync(p);}
function ownJson(n){return JSON.parse(read(path.join(own,n)).toString("utf8"));}
const recipe=ownJson("INDEPENDENT_INPUT_RECIPE.json");
const helpers=read(path.join(own,recipe.hash_helpers)).toString("utf8");
const H=new Function(helpers+";return {pins,canon,treeFromFiles,gitTreeHash,utf8,crc32,bytePin};")();
const files=Object.fromEntries(recipe.whole_text_paths.map(n=>[n,read(path.join(packet,n)).toString("utf8")]));
const observed=ownJson(recipe.binary_readback).rows,binary={};
for(const n of recipe.binary_original_paths){
 const bytes=read(path.join(packet,n));
 binary[n]={...H.bytePin(Array.from(bytes)),mode:"100644",returned_sha:observed[n].returned_sha,canonical_base64:Buffer.from(bytes.toString("base64"),"base64").equals(bytes)};
}
const git=ownJson(recipe.git_inputs),code=read(path.join(own,recipe.checker)).toString("utf8");
const verify=new Function(code+";return verifyIndependent56;")();
const result=verify({files,git,binary},H),text=JSON.stringify(result)+"\n";
fs.writeFileSync(output,text);
const frozen=read(path.join(own,"INDEPENDENT_DATA_CHECKS.json")).toString("utf8");
if(text!==frozen)throw Error("Complete independent DATA reproduction differs; output is retained");
const correction=ownJson("REVIEWER_SELECTOR_CORRECTIONS.json");
const initial=JSON.parse(text);
for(const r of correction.complete_record_inverse){
 if(H.canon(initial.checks[r.index])!==H.canon(r.after))throw Error("Current record inverse mismatch");
 initial.checks[r.index]=r.before;
}
Object.assign(initial,correction.initial_report_top_level);
if(H.canon(H.pins(JSON.stringify(initial)+"\n"))!==H.canon(correction.initial_full_report))throw Error("Initial complete report inverse differs");
let initialCode=code.slice(correction.checker_container_prefix.length,-correction.checker_container_suffix.length);
for(const r of [...correction.exact_checker_forward_inverse].reverse()){
 if(initialCode.split(r.after).length!==2)throw Error("Initial checker inverse ambiguous");
 initialCode=initialCode.replace(r.after,r.before);
}
if(H.canon(H.pins(initialCode))!==H.canon(correction.initial_checker))throw Error("Initial whole checker inverse differs");
console.log(JSON.stringify({status:result.status,checks:result.check_count,failed:result.failed_count,whole_texts:result.whole_text_count,binary_originals:result.fresh_saved_binary_count,byte_exact:true,initial_report_inverse:true,initial_checker_inverse:true}));
if(result.failed_count)process.exitCode=1;

