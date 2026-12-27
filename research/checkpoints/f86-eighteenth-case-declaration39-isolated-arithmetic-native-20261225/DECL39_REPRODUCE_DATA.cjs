const fs=require("fs"),path=require("path");
const [packet,rowsFile,out]=process.argv.slice(2);
if(!packet||!rowsFile||!out)throw Error("node DECL39_REPRODUCE_DATA.cjs PACKET ACTUAL_ROWS_JSON REPORT_JSON");
const recipe=JSON.parse(fs.readFileSync(path.join(packet,"DECL39_DATA_INPUT_RECIPE.json"),"utf8"));
const files={};for(const p of recipe.paths)files[p]=fs.readFileSync(path.join(packet,p),"utf8");
const H=new Function(files["DECL39_HASH_HELPERS.js"]+";return {fingerprint,canon};")();
const check=new Function(files["DECL39_DATA_CHECKER.js"]+";return verifyCase39Gate;")();
const raw=JSON.parse(fs.readFileSync(rowsFile,"utf8")),rows=Array.isArray(raw)?raw:raw.rows;
const result=check({files,rows},H);fs.writeFileSync(out,H.canon(result)+"\n");
if(result.status!=="PASS")process.exitCode=1;

