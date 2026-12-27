"use strict";
const fs=require("fs"),path=require("path"),vm=require("vm");
const [packet,output]=process.argv.slice(2);if(!packet||!output)throw Error("Usage: node DECL38_REPRODUCE_DATA.cjs PACKET OUTPUT");
const recipe=JSON.parse(fs.readFileSync(path.join(packet,"DECL38_DATA_INPUT_RECIPE.json"),"utf8"));
const files={};for(const row of recipe.inputs)files[row.path]=fs.readFileSync(path.join(packet,row.path),"utf8");
const context=vm.createContext({});vm.runInContext(files["DECL38_HASH_HELPERS.js"]+"\n"+files["DECL38_DATA_CHECKER.js"],context);
context.files=files;const report=vm.runInContext("verifyCase38Gate(files,{fingerprint,canon})",context);
fs.writeFileSync(output,JSON.stringify(report,null,2)+"\n");if(report.failed!==0)process.exitCode=1;
