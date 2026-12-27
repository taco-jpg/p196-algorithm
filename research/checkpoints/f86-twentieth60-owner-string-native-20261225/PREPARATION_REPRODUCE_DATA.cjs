"use strict";
const fs=require("fs"),path=require("path");
if(process.argv.length!==4)throw Error("Usage: node PREPARATION_REPRODUCE_DATA.cjs PACKET REPORT");
const packet=path.resolve(process.argv[2]),read=n=>fs.readFileSync(path.join(packet,n),"utf8"),recipe=JSON.parse(read("PREPARATION_DATA_INPUT_RECIPE.json")),files={};
for(const row of recipe.inputs)files[row.path]=read(row.path);files["PREPARATION_DATA_INPUT_RECIPE.json"]=read("PREPARATION_DATA_INPUT_RECIPE.json");
const H=new Function(read(recipe.hash_helpers)+";return {fingerprint,canon,buildGitTree,utf8,sha1bytes};")(),verify=new Function(read(recipe.checker)+";return verifyTwentieth60Preparation;")(),result=verify(files,H);
fs.writeFileSync(process.argv[3],JSON.stringify(result,null,2)+"\n");if(result.failed)process.exitCode=1;
