import fs from "node:fs";
import path from "node:path";
const root=path.resolve(process.argv[2]||".");
const read=p=>fs.readFileSync(path.join(root,p),"utf8");
const index=JSON.parse(read("author_inputs.json"));
const integrity=read("integrity.js");
const H=new Function(integrity+";return {pin};")();
const I={};
for(const [key,p] of Object.entries(index.inputs)){
  const body=read(index.input_paths[key]),got=H.pin(body);
  if(JSON.stringify(got)!==JSON.stringify(p))throw Error("Input mismatch: "+key);
  I[key]=body;
}
const code=read("author_check.js");
if(JSON.stringify(H.pin(code))!==JSON.stringify(index.checker))throw Error("Checker mismatch");
if(JSON.stringify(H.pin(integrity))!==JSON.stringify(index.integrity))throw Error("Integrity helper mismatch");
const run=new Function(code+";return runAuthor;")();
const result=run(I,H.pin);
const output=path.join(root,"author_reproduced.json");
fs.writeFileSync(output,JSON.stringify(result,null,2)+"\n");
console.log(JSON.stringify({status:result.status,passed:result.checks_passed,failed:result.failures_count,output,native_actions:0}));
if(result.failures_count)process.exitCode=1;
