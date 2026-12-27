"use strict";
const fs=require("node:fs"),path=require("node:path"),vm=require("node:vm");
const root=path.resolve(process.argv[2]||"."),out=process.argv[3];if(!out)throw Error("Usage: node REPRODUCE_REVIEW.cjs REVIEW_DIRECTORY OUTPUT_JSON");
const read=p=>fs.readFileSync(path.join(root,p),"utf8");
const recipe=JSON.parse(read("REVIEW_INPUT_RECIPE.json")),files={};
for(const r of recipe.ordered_inputs)files[r.input_key]=read(r.path);
const H=vm.runInNewContext(read(recipe.helpers)+"\n({fingerprint,canon,utf8,sha1bytes,sha256bytes,hashEntries,buildGitTree})");
const check=vm.runInNewContext(read(recipe.checker)+"\nverifyCase38Controls");
const result=check({files,meta:JSON.parse(read(recipe.metadata))},H);
fs.writeFileSync(out,JSON.stringify(result,null,2)+"\n");
if(result.failed)process.exitCode=1;

