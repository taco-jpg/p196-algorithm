"use strict";
// Portable DATA only; no Lean or external calls.
const fs=require("node:fs");
const [inputPath,checkerPath]=process.argv.slice(2);
if(!inputPath||!checkerPath)throw Error("usage: node REPRODUCE.cjs AUTHOR_INPUTS.json AUTHOR_CHECKER.js");
const input=JSON.parse(fs.readFileSync(inputPath,"utf8"));
const check=new Function(fs.readFileSync(checkerPath,"utf8")+";return authorCheck;")();
process.stdout.write(JSON.stringify(check(input),null,2)+"\n");
