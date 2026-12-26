import {readFileSync} from "node:fs";
const read=n=>readFileSync(new URL(n,import.meta.url),"utf8");
const I=JSON.parse(read("AUTHOR_INPUTS.json"));
const H=new Function(read("pin_factory.js"))();
const parse=new Function("return ("+read("parse_declarations.js")+")")();
const check=new Function("return ("+read("check_author.js")+")")();
const result=check(I,H,parse);
console.log(JSON.stringify(result,null,2));
if(result.checks_failed!==0)process.exitCode=1;
