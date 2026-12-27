import fs from "node:fs";
import path from "node:path";
const dir=path.resolve(process.argv[2]||"."),out=path.resolve(process.argv[3]||path.join(dir,"reproduced"));
const inputRaw=fs.readFileSync(path.join(dir,"BUILD_INPUTS.json"),"utf8");
const code=fs.readFileSync(path.join(dir,"build_source.js"),"utf8");
const recipe=JSON.parse(fs.readFileSync(path.join(dir,"REPRODUCTION.json"),"utf8"));
const input=JSON.parse(inputRaw),{H,U}=new Function(input.utilities.hash_and_source+"return {H,U};")();
function exact(raw,want,label){const p=H.textPin(raw);for(const k of["bytes","sha256","git_blob"])if(p[k]!==want[k])throw Error(label+" "+k);}
exact(inputRaw,recipe.complete_input,"input");exact(code,recipe.builder,"builder");
const result=new Function(code+"return build;")()(input);
for(const f of recipe.outputs){const raw=result.files[f.path];if(typeof raw!=="string")throw Error("missing "+f.path);exact(raw,f,f.path);const target=path.resolve(out,f.path);if(!target.startsWith(out+path.sep))throw Error("unsafe path");fs.mkdirSync(path.dirname(target),{recursive:true});fs.writeFileSync(target,raw,"utf8");if(fs.readFileSync(target,"utf8")!==raw)throw Error("readback");}
process.stdout.write(JSON.stringify({status:"PASS_AUTHOR_SOURCE_ONLY",passed:result.report.passed,findings:result.report.findings_count,source:H.textPin(result.source),audit:H.textPin(result.audit),report:H.textPin(U.json(result.report)),native:0})+"\n");
