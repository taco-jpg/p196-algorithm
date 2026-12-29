"use strict";
const fs=require("node:fs"),path=require("node:path");
const root=__dirname,files={};
function read(p){if(path.isAbsolute(p)||p.split(/[\\/]/).includes(".."))throw Error("Unsafe report path");return fs.readFileSync(path.join(root,p),"utf8");}
const manifest=JSON.parse(read("INPUTS_MANIFEST.json")),artifacts=JSON.parse(read("ARTIFACT_BINDINGS.json"));
for(const p of new Set(["INPUTS_MANIFEST.json","ARTIFACT_BINDINGS.json","CONTROL_REVIEW.json","CHECKS.json",...manifest.values.map(x=>x.file),...artifacts.files.map(x=>x.path)]))files[p]=read(p);
const result=require("./run_returned_runner.cjs").runReturned(files);
process.stdout.write(JSON.stringify(result,null,2)+"\n");
