"use strict";
const fs=require("fs"),verify=require("./author_check.cjs");
const result=verify(JSON.parse(fs.readFileSync("author_inputs.json","utf8")));
process.stdout.write(JSON.stringify(result,null,2)+"\n");
process.exitCode=result.failed?1:0;
