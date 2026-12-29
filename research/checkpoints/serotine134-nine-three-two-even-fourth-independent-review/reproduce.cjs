"use strict";
const fs=require("fs"),path=require("path");
const {runReturnedRunner}=require("./run_returned_runner.cjs");
const result=runReturnedRunner(relative=>fs.readFileSync(path.join(__dirname,relative),"utf8"));
process.stdout.write(JSON.stringify(result,null,2)+"\n");
