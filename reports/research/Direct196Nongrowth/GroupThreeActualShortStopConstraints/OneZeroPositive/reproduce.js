"use strict";
const fs=require("node:fs"),path=require("node:path");
const base=process.argv[2]||process.cwd();
const read=n=>fs.readFileSync(path.join(base,n),"utf8");
const analyze=new Function(read("analyze.js")+";return analyze;")();
const got=JSON.stringify(analyze(JSON.parse(read("INPUTS.json"))),null,2)+"\n";
if(got!==read("RESULT.json"))throw Error("complete DATA mismatch");
process.stdout.write("PASS: complete positive necessary-state DATA exact; no Lean or realization claim.\n");
