"use strict";
const fs=require("fs"),path=require("path");
const root=path.resolve(process.argv[2]||"."),out=process.argv[3];
const read=p=>fs.readFileSync(path.join(root,p),"utf8");
const recipe=JSON.parse(read("DATA_INPUT_RECIPE.json"));
const H=new Function(read(recipe.hash_helper)+";return {fingerprint,canon};")();
const files={};
for(const row of recipe.inputs){const body=read(row.file),actual=H.fingerprint(body);for(const key of ["bytes","sha256","git_blob_sha1","mode"])if(actual[key]!==row[key])throw Error("Input mismatch: "+row.file+" "+key);files[row.file]=body;}
const verify=new Function(files[recipe.checker]+";return "+recipe.entrypoint+";")();
const report=verify(files,H),serialized=JSON.stringify(report,null,2)+"\n";
if(report.failed!==0||report.check_count!==recipe.expected_checks)throw Error("Current DATA predicates failed");
if(serialized!==read(recipe.saved_report))throw Error("Current report differs from frozen author report");
if(out)fs.writeFileSync(out,serialized);else process.stdout.write(serialized);
