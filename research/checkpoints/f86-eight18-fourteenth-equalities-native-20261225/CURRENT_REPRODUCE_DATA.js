// Read-only DATA driver. No project, controller, helper, Lean, model or provider execution.
const fs=require("fs"),path=require("path");
const root=path.resolve(process.argv[2]), rowFile=path.resolve(process.argv[3]);
const recipe=JSON.parse(fs.readFileSync(path.join(root,"CURRENT_DATA_INPUT_RECIPE.json"),"utf8"));
const files=Object.fromEntries(recipe.whole_text_paths.map(p=>[p,fs.readFileSync(path.join(root,p),"utf8")]));
const rows=JSON.parse(fs.readFileSync(rowFile,"utf8"));
const H=Function(fs.readFileSync(path.join(root,"CURRENT_HASH_HELPERS.js"),"utf8")+";return {fingerprint};")();
const check=eval(fs.readFileSync(path.join(root,"CURRENT_DATA_CHECKER.js"),"utf8"));
const result=check({files,rows:Array.isArray(rows)?rows:rows.rows},H.fingerprint);
process.stdout.write(JSON.stringify(result,null,2)+"\n");
if(result.failed)process.exitCode=1;

