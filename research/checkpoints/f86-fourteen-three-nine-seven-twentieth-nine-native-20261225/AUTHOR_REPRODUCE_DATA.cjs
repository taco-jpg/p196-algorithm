const fs=require("fs"),path=require("path"),vm=require("vm");
const [dir,rowsPath,out]=process.argv.slice(2);if(!dir||!rowsPath||!out)throw Error("Usage: node AUTHOR_REPRODUCE_DATA.cjs PACKET CURRENT_GIT_ROWS.json REPORT.json");
const recipe=JSON.parse(fs.readFileSync(path.join(dir,"AUTHOR_DATA_INPUT_RECIPE.json"),"utf8")),files=Object.fromEntries(recipe.paths.map(p=>[p,fs.readFileSync(path.join(dir,p),"utf8")]));
const raw=JSON.parse(fs.readFileSync(rowsPath,"utf8")),rows=Array.isArray(raw)?raw:raw.rows||raw.complete_actual_leaf_bindings;
const s={};vm.createContext(s);vm.runInContext(fs.readFileSync(path.join(dir,"AUTHOR_HASH_HELPERS.js"),"utf8")+"\nthis.H={fingerprint,canon,utf8,sha1bytes,sha256bytes,hashEntries,buildGitTree};",s);
vm.runInContext(fs.readFileSync(path.join(dir,"AUTHOR_DATA_CHECKER.js"),"utf8")+"\nthis.verify=verifyNine61AdmittedGate;",s);
const report=s.verify({files,rows},s.H);fs.writeFileSync(out,JSON.stringify(report,null,2)+"\n");if(report.failed.length)process.exitCode=1;
