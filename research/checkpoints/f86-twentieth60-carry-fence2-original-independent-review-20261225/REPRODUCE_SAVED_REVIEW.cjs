"use strict";
const fs=require("fs"),path=require("path");
const packet=path.resolve(process.argv[2]),output=path.resolve(process.argv[3]);
const read=p=>fs.readFileSync(path.join(packet,p),"utf8"),J=p=>JSON.parse(read(p));
const recipe=J("REVIEW_INPUT_RECIPE.json");
const H=eval(read(recipe.hash_helpers)+"\n({fingerprint,canon,utf8,sha1bytes,sha256bytes,buildGitTree,hashEntries})");
const files=Object.fromEntries(recipe.actual_files.map(p=>[p,read(recipe.actual_prefix+p)]));
const reference=Object.fromEntries(recipe.references.map(p=>[p,read(recipe.reference_prefix+p)]));
const I={files,reference,...J(recipe.metadata)};
for(const[k,p]of Object.entries(recipe.inputs))I[k]=read(p);
I.carrier_result=J(recipe.carrier_result);
if(process.argv[4]==="--reconstruct-carrier"){
 const reconstruct=eval(read(recipe.carrier_checker)+"\nreconstructSavedObject");
 I.carrier_result=reconstruct(files,JSON.parse(files["OBJECT_BASE64_CHUNKS.json"]),H);
}
const check=eval(read(recipe.checker)+"\nreviewSavedTwentiethCarryOriginal");
const result=check(I,H);
fs.writeFileSync(output,JSON.stringify(result,null,2)+"\n");
if(result.failed.length)process.exitCode=1;
