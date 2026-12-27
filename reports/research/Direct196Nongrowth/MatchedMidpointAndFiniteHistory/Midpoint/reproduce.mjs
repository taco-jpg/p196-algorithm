import fs from "node:fs";
import path from "node:path";
const dir=path.resolve(process.argv[2]||"."),outDir=path.resolve(process.argv[3]||path.join(dir,"reproduced"));
const raw=fs.readFileSync(path.join(dir,"BUILD_INPUTS.json"),"utf8"),code=fs.readFileSync(path.join(dir,"build_source.js"),"utf8");
const recipe=JSON.parse(fs.readFileSync(path.join(dir,"REPRODUCTION.json"),"utf8"));
const api=new Function(code+"\nreturn {run,H,U};")();
function exact(raw,want,label){const p=api.H.textPin(raw);if(p.bytes!==want.bytes||p.sha256!==want.sha256||p.git_blob!==want.git_blob)throw Error(label+" identity");}
exact(raw,recipe.complete_input,"input");exact(code,recipe.builder_checker,"builder");
const result=api.run(JSON.parse(raw));
for(const f of recipe.outputs){
 const text=result.files[f.path];if(typeof text!=="string")throw Error("missing "+f.path);
 exact(text,f,f.path);const target=path.resolve(outDir,f.path);
 if(!target.startsWith(outDir+path.sep))throw Error("unsafe output path");
 fs.mkdirSync(path.dirname(target),{recursive:true});fs.writeFileSync(target,text,"utf8");
 if(fs.readFileSync(target,"utf8")!==text)throw Error("file readback");
}
process.stdout.write(JSON.stringify({status:"PASS_SOURCE_ONLY",passed:56,findings:12,
 source:api.H.textPin(result.source),audit:api.H.textPin(result.audit),
 report:api.H.textPin(api.U.json(result.report)),native:0})+"\n");
