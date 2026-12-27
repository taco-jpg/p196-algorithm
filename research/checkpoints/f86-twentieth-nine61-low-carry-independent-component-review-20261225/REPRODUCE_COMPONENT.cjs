"use strict";
const fs=require("node:fs"),path=require("node:path"),vm=require("node:vm");
const [root,out]=process.argv.slice(2);if(!root||!out)throw Error("usage: node REPRODUCE_COMPONENT.cjs PACKET OUTPUT_JSON");
const read=p=>fs.readFileSync(path.join(root,p),"utf8"),recipe=JSON.parse(read("DATA_INPUT_RECIPE.json"));
const H=vm.runInNewContext(read(recipe.hash_helpers)+"\n({fingerprint,canon,utf8,sha1bytes,sha256bytes,hashEntries,buildGitTree})"),input={files:{},evidence:{}};
for(const group of ["files","evidence"])for(const r of recipe[group]){const body=read(r.file),p=H.fingerprint(body);if(p.bytes!==r.bytes||p.sha256!==r.sha256||p.git_blob_sha1!==r.git_blob_sha1)throw Error("input identity: "+r.file);input[group][r.key]=body;}
const run=vm.runInNewContext(read(recipe.checker)+"\nverifyNine61LowCarrySourceComponent"),report=run(input,H),body=JSON.stringify(report,null,2)+"\n";
if(body!==read(recipe.expected_report.file))throw Error("report byte mismatch");fs.writeFileSync(out,body);if(report.failed_count)process.exitCode=1;
