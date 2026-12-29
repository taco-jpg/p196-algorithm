"use strict";
const fs=require("node:fs"),path=require("node:path"),{runReturned}=require("./run_returned_runner.cjs");
process.stdout.write(JSON.stringify({...runReturned(f=>fs.readFileSync(path.join(__dirname,f),"utf8")),execution:"Returned source-only author CJS checks via Node CLI"},null,2)+"\n");
