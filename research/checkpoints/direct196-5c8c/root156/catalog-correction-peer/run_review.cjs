"use strict";
const fs=require("node:fs"),path=require("node:path");
const root=__dirname;
const H=new Function(fs.readFileSync(path.join(root,"hash_identity.js"),"utf8"))();
const review=new Function(fs.readFileSync(path.join(root,"review.js"),"utf8"))();
const result=review(JSON.parse(fs.readFileSync(path.join(root,"inputs.json"),"utf8")),H,JSON.parse(fs.readFileSync(path.join(root,"provenance.json"),"utf8")));
process.stdout.write(JSON.stringify(result,null,2)+"\n");
process.exitCode=result.failed?1:0;
