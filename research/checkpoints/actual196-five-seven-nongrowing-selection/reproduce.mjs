import { readFileSync } from "node:fs";
const I=JSON.parse(readFileSync("AUTHOR_INPUTS.json","utf8"));
const H=new Function(readFileSync("hashRuntime.js","utf8")+";return H;")();
const checkSource=new Function(readFileSync("check_source.js","utf8")+";return checkSource;")();
const result=checkSource(I,H);
console.log(JSON.stringify(result));
if(result.failed)process.exitCode=1;
