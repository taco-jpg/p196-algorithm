const fs=require("fs"),path=require("path");
const [root,out]=process.argv.slice(2);
if(!root||!out)throw Error("Usage: node AUTHOR_REPRODUCE_DATA.cjs PACKET_DIRECTORY OUTPUT_JSON");
const read=p=>fs.readFileSync(path.join(root,p),"utf8");
const recipeText=read("AUTHOR_DATA_INPUT_RECIPE.json"),recipe=JSON.parse(recipeText);
const files={"AUTHOR_DATA_INPUT_RECIPE.json":recipeText};
for(const r of recipe.rows)files[r.path]=read(r.path);
const H=new Function(read("AUTHOR_HASH_HELPERS.js")+";return {fingerprint,canon,buildGitTree,utf8,sha1bytes};")();
const verify=new Function(read("AUTHOR_DATA_CHECKER.js")+";return verifyMiddleSixContinuation;")();
const report=verify(files,H);
fs.writeFileSync(out,JSON.stringify(report,null,2)+"\n");
if(report.failed)process.exitCode=1;

