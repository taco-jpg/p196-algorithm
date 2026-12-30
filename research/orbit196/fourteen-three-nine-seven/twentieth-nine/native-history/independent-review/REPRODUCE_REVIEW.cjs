"use strict";
const fs=require("fs"),path=require("path"),vm=require("vm");
const packet=process.argv[2],output=process.argv[3];
if(!packet||!output)throw Error("Usage: node REPRODUCE_REVIEW.cjs PACKET OUTPUT_JSON");
const read=p=>fs.readFileSync(path.join(packet,p),"utf8");
const recipe=JSON.parse(read("INPUT_RECIPE.json"));
const H=vm.runInNewContext(read(recipe.hash_helper)+"\n({fingerprint,canon,utf8,sha1bytes,sha256bytes,buildGitTree,hashEntries})");
const check=vm.runInNewContext("("+read(recipe.checker)+")");
const objectCheck=vm.runInNewContext("("+read(recipe.object_checker)+")");
const files=Object.fromEntries(recipe.files.map(r=>[r.input_path,read(r.review_path)]));
const references=Object.fromEntries(recipe.references.map(r=>[r.path.slice("references/".length),read(r.path)]));
for(const r of recipe.files){const p=H.fingerprint(files[r.input_path]);for(const k of ["bytes","sha256","git_blob_sha1","mode"])if(p[k]!==r[k])throw Error("Input binding differs "+r.input_path+" "+k);}
for(const r of recipe.references){const p=H.fingerprint(references[r.path.slice("references/".length)]);for(const k of ["bytes","sha256","git_blob_sha1","mode"])if(p[k]!==r[k])throw Error("Reference differs "+r.path+" "+k);}
const a=recipe.auxiliary,objectResult=objectCheck(files,JSON.parse(files["OBJECT_BASE64_CHUNKS.json"]),H);
if(H.canon(objectResult)!==H.canon(JSON.parse(read(a.object_result))))throw Error("Whole saved object reconstruction differs");
const input={files,references,evidence:JSON.parse(read(a.evidence)),object_result:objectResult,active_pins_text:read(a.active_pins_text),activation_text:read(a.activation_text),root_readback_text:read(a.root_readback_text),prejoin_context_text:read(a.prejoin_context_text)};
const report=check(input,H),text=JSON.stringify(report,null,2)+"\n";
if(text!==read(recipe.expected_report))throw Error("Independent report differs");
fs.writeFileSync(output,text);
process.stdout.write(JSON.stringify({status:report.status,check_count:report.check_count,failed:report.failed.length})+"\n");
