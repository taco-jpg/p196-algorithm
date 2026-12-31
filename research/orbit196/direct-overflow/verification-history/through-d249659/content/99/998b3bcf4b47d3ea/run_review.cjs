"use strict";
const fs=require("node:fs"),path=require("node:path");
const get=n=>fs.readFileSync(path.join(__dirname,n),"utf8");
const result=new Function(get("review.js"))()(JSON.parse(get("inputs.json")),new Function(get("hash_identity.js"))(),new Function(get("source_parse.js"))());
process.stdout.write(JSON.stringify(result,null,2)+"\n");process.exitCode=result.failed?1:0;
