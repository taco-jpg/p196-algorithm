"use strict";
const fs=require("node:fs"),path=require("node:path");
const get=n=>fs.readFileSync(path.join(__dirname,n),"utf8");
const R=new Function(get("review.js"))()(JSON.parse(get("inputs.json")),new Function(get("hash_identity.js"))());
process.stdout.write(JSON.stringify(R,null,2)+"\n");process.exitCode=R.failed?1:0;
