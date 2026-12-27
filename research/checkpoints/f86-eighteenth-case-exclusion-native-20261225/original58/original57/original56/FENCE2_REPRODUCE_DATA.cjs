"use strict";
// Pure DATA reproduction; does not import or execute project code.
const fs=require("fs"),path=require("path");
const [packet,rowsFile,output]=process.argv.slice(2);
if(!packet||!rowsFile||!output)throw Error("usage: node FENCE2_REPRODUCE_DATA.cjs PACKET CURRENT_GIT_ROWS.json OUTPUT_JSON");
const read=p=>fs.readFileSync(path.join(packet,p),"utf8");
const recipe=JSON.parse(read("FENCE2_DATA_INPUT_RECIPE.json"));
const files={};for(const p of recipe.whole_text_paths){if(path.isAbsolute(p)||p.split("/").some(x=>!x||x==="."||x==="..")||p.includes("\\"))throw Error("unsafe recipe path");files[p]=read(p);}
const H=new Function(read("FENCE2_HASH_HELPERS.js")+";return {pins,canon,treeFromFiles};")();
const verify=new Function(read("FENCE2_DATA_CHECKER.js")+";return verifyFence2Authority56;")();
const raw=JSON.parse(fs.readFileSync(rowsFile,"utf8")),rows=Array.isArray(raw)?raw:raw.rows;
const result=verify({files,rows},H);const text=JSON.stringify(result,null,2)+"\n";
fs.writeFileSync(output,text);const expected=read("FENCE2_DATA_CHECKS.json");
console.log(JSON.stringify({status:result.status,checks:result.check_count,failed:result.failed.length,exact_report:text===expected}));
if(result.failed.length||text!==expected)process.exitCode=1;
