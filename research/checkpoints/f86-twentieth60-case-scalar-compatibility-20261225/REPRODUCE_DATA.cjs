const fs=require("fs"),path=require("path");
const [root,out]=process.argv.slice(2);if(!root||!out)throw Error("usage: node REPRODUCE_DATA.cjs PACKET OUTPUT_JSON");
const read=p=>fs.readFileSync(path.join(root,p),"utf8");
const recipeBody=read("DATA_INPUT_RECIPE.json"),recipe=JSON.parse(recipeBody),files={"DATA_INPUT_RECIPE.json":recipeBody};
for(const p of recipe.paths)files[p]=read(p);
const H=new Function(files["DATA_HASH_HELPERS.js"]+";return {fingerprint,canon};")();
const verify=new Function(files["SCALAR_COMPATIBILITY_DATA_CHECKER.js"]+";return verifyNative60ScalarCompatibility;")();
const report=verify(files,H);fs.writeFileSync(out,JSON.stringify(report,null,2)+"\n");if(report.failed)process.exitCode=1;
