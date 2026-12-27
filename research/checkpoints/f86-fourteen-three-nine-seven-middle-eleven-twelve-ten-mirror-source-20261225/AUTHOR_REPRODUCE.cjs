const fs=require("fs"),path=require("path"),vm=require("vm");
const [root,out]=process.argv.slice(2);if(!root||!out)throw Error("Usage: node AUTHOR_REPRODUCE.cjs PACKET OUTPUT");
const read=p=>fs.readFileSync(path.join(root,p),"utf8");
const recipe=JSON.parse(read("AUTHOR_DATA_INPUT_RECIPE.json"));
const files=Object.fromEntries(recipe.inputs.map(x=>[x.file,read(x.file)]));files["AUTHOR_DATA_INPUT_RECIPE.json"]=read("AUTHOR_DATA_INPUT_RECIPE.json");
const env={};vm.createContext(env);vm.runInContext(read("AUTHOR_HASH_HELPERS.js")+"\nthis.H={fingerprint,canon,buildGitTree,utf8,sha1bytes,sha256bytes};",env);vm.runInContext(read("AUTHOR_DATA_CHECKER.js")+"\nthis.verify=verifyMirror23Packet;",env);
const report=env.verify(files,env.H);fs.writeFileSync(out,JSON.stringify(report,null,2)+"\n");if(report.failed)process.exitCode=1;
