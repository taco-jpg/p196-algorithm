import fs from "node:fs";
import path from "node:path";
const root=process.argv[2] || ".";
const manifest=JSON.parse(fs.readFileSync(path.join(root,"input_manifest.json"),"utf8"));
const B=Object.fromEntries(Object.keys(manifest.inputs).map(k=>[k,fs.readFileSync(path.join(root,"inputs",k+".txt"),"utf8")]));
const checker=fs.readFileSync(path.join(root,"reviewer.js"),"utf8");
const result=new Function(checker)()(B);
fs.writeFileSync(path.join(root,"reproduced_checks.json"),JSON.stringify(result,null,2)+"\n");
console.log(JSON.stringify({status:result.status,pass_count:result.pass_count,fail_count:result.fail_count,failed:result.failed},null,2));
process.exitCode=result.fail_count?1:0;

