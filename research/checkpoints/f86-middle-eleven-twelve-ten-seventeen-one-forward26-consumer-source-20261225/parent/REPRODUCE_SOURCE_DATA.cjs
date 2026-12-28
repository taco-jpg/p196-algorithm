const fs=require("fs"),path=require("path"),vm=require("vm");
const [root,out]=process.argv.slice(2);if(!root||!out)throw Error("usage: node REPRODUCE_SOURCE_DATA.cjs PACKET OUTPUT_JSON");
const recipeText=fs.readFileSync(path.join(root,"AUTHOR_DATA_INPUT_RECIPE.json"),"utf8"),recipe=JSON.parse(recipeText),files={"AUTHOR_DATA_INPUT_RECIPE.json":recipeText};
for(const r of recipe.inputs)files[r.path]=fs.readFileSync(path.join(root,r.path),"utf8");
const context=vm.createContext({});
vm.runInContext(files[recipe.helper]+"\nthis.H={fingerprint,canon,utf8,sha1bytes,sha256bytes,buildGitTree,hashEntries};",context);
vm.runInContext(files[recipe.checker]+"\nthis.verify=verifySeventeenOneColumn24Source;",context);
const result=context.verify(files,context.H);fs.writeFileSync(out,JSON.stringify(result,null,2)+"\n");
if(result.failure_count)process.exitCode=1;
