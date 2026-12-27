"use strict";
const fs=require("fs"),path=require("path");
const [packet,rowsFile,reportFile]=process.argv.slice(2);
if(!packet||!rowsFile||!reportFile)throw Error("usage: node CARRY_AUTHOR_REPRODUCE_DATA.cjs PACKET ACTUAL_ROWS.json REPORT.json");
const root=path.resolve(packet),recipe=JSON.parse(fs.readFileSync(path.join(root,"CARRY_AUTHOR_DATA_INPUT_RECIPE.json"),"utf8"));
const files={};
for(const name of recipe.paths){
 if(name.startsWith("/")||name.split("/").some(x=>["",".",".."].includes(x)))throw Error("unsafe DATA path");
 const file=path.join(root,name),st=fs.lstatSync(file);
 if(!st.isFile()||st.isSymbolicLink())throw Error("nonregular DATA input");
 files[name]=fs.readFileSync(file,"utf8");
}
const H=new Function(files["CARRY_AUTHOR_HASH_HELPERS.js"]+";return {fingerprint,canon,buildGitTree,utf8,sha1bytes};")();
const verify=new Function(files["CARRY_AUTHOR_DATA_CHECKER.js"]+";return verifyCarryModulo57Gate;")();
const value=JSON.parse(fs.readFileSync(rowsFile,"utf8")),rows=Array.isArray(value)?value:value.rows;
const report=verify({files,rows},H);
fs.writeFileSync(reportFile,JSON.stringify(report,null,2)+"\n");
process.stdout.write(JSON.stringify({checks:report.checks,failed:report.failed,whole_recipe_texts:report.whole_recipe_texts,current_rows:report.current_rows})+"\n");
if(report.failed)process.exitCode=1;
