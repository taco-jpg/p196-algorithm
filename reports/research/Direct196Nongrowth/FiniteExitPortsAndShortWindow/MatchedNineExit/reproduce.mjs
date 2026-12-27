import fs from "node:fs";
import path from "node:path";
const base=path.resolve(process.argv[2]||".");
const outDir=path.resolve(process.argv[3]||path.join(base,"reproduced"));
const inputRaw=fs.readFileSync(path.join(base,"BUILD_INPUTS.json"),"utf8");
const code=fs.readFileSync(path.join(base,"build_source.js"),"utf8");
const recipe=JSON.parse(fs.readFileSync(path.join(base,"REPRODUCTION.json"),"utf8"));
const api=new Function(code+"\nreturn {run,H,U};")();
function same(actual,expected,label){
 if(actual.bytes!==expected.bytes||actual.sha256!==expected.sha256||actual.git_blob!==expected.git_blob)
   throw Error("identity mismatch: "+label);
}
same(api.H.textPin(inputRaw),recipe.complete_input,"complete input");
same(api.H.textPin(code),recipe.builder_checker,"builder/checker");
const result=api.run(JSON.parse(inputRaw));
for(const member of recipe.outputs){
 const raw=result.files[member.path];
 if(typeof raw!=="string")throw Error("missing output: "+member.path);
 same(api.H.textPin(raw),member,member.path);
 const target=path.resolve(outDir,member.path);
 if(!target.startsWith(outDir+path.sep))throw Error("unsafe output path");
 fs.mkdirSync(path.dirname(target),{recursive:true});
 fs.writeFileSync(target,raw,"utf8");
 if(fs.readFileSync(target,"utf8")!==raw)throw Error("output readback: "+member.path);
}
process.stdout.write(JSON.stringify({status:"PASS_SOURCE_ONLY",passed:result.report.passed,
 findings:result.report.finding_count,outputs:recipe.outputs.length,
 source:api.H.textPin(result.source),audit:api.H.textPin(result.audit),
 report:api.H.textPin(api.U.json(result.report)),native_runs:0})+"\n");
