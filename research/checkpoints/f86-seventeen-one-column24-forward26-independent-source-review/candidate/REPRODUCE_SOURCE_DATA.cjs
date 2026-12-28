const fs=require("fs"),path=require("path"),vm=require("vm");
const [packet,output]=process.argv.slice(2);
if(!packet||!output)throw Error("Usage: node REPRODUCE_SOURCE_DATA.cjs PACKET OUTPUT_JSON");
const read=p=>fs.readFileSync(path.join(packet,p),"utf8");
const recipe=JSON.parse(read("AUTHOR_DATA_INPUT_RECIPE.json"));
const files=Object.fromEntries(recipe.inputs.map(r=>[r.path,read(r.path)]));
files["AUTHOR_DATA_INPUT_RECIPE.json"]=read("AUTHOR_DATA_INPUT_RECIPE.json");
const c=vm.createContext({});
vm.runInContext(files["AUTHOR_HASH_HELPERS.js"]+"\nthis.H={fingerprint,canon,utf8,sha1bytes,sha256bytes,buildGitTree,hashEntries};",c);
vm.runInContext(files["AUTHOR_DATA_CHECKER.js"]+"\nthis.run=verifySeventeenOneForward26Source;",c);
const report=c.run(files,c.H);
fs.writeFileSync(output,JSON.stringify(report,null,2)+"\n");
if(report.failed)process.exitCode=1;

