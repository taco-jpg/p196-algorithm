import fs from "node:fs";
const read = n => fs.readFileSync(new URL(n, import.meta.url), "utf8");
const H = new Function(read("pin_factory.js"))();
const parse = new Function("return ("+read("parse_declarations.js")+")")();
const verify = new Function("return ("+read("check_author.js")+")")();
const result = verify(JSON.parse(read("AUTHOR_INPUTS.json")),H,parse);
console.log(JSON.stringify(result,null,2));
if(result.checks_failed)process.exitCode=1;
