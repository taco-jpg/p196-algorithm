"use strict";
const fs=require("fs"),verify=require("./peer_check.cjs");
const input=JSON.parse(fs.readFileSync("peer_inputs.json","utf8"));
const result=verify(input);
process.stdout.write(JSON.stringify(result,null,2)+"\n");
process.exitCode=result.failed?1:0;
