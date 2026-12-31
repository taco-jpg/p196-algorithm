"use strict";
const fs=require("fs");
const verify=require("./verify.js");
const input=JSON.parse(fs.readFileSync("INPUTS.json","utf8"));
const result=verify(input);
process.stdout.write(JSON.stringify(result,null,2)+"\n");
process.exitCode=result.failed?1:0;
