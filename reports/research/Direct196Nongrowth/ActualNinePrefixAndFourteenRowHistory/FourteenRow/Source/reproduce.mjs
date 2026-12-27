import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
const root=path.resolve(process.argv[2]||".");
const outputDir=path.resolve(process.argv[3]||path.join(root,"replayed"));
const pin=(text)=>{const b=Buffer.from(text,"utf8");return {bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.from("blob "+b.length+"\0")).update(b).digest("hex")};};
const exact=(got,want,label)=>{for(const k of ["bytes","sha256","git_blob"])if(got[k]!==want[k])throw new Error("Pin mismatch: "+label+" "+k);};
const recipe=JSON.parse(fs.readFileSync(path.join(root,"REPRODUCTION.json"),"utf8"));
const inputRaw=fs.readFileSync(path.join(root,"BUILD_INPUTS.json"),"utf8");
const builderRaw=fs.readFileSync(path.join(root,"build_source.js"),"utf8");
exact(pin(inputRaw),recipe.input,"input");
exact(pin(builderRaw),recipe.builder,"builder");
const result=new Function(builderRaw+"\nreturn buildFourteenCertificate;")()(JSON.parse(inputRaw));
if(result.report.passed!==163||result.report.findings_count!==18)throw new Error("Unexpected source validation counts");
if(Object.keys(result.files).length!==recipe.expected_outputs.length)throw new Error("Output count mismatch");
for(const item of recipe.expected_outputs){const raw=result.files[item.path];if(typeof raw!=="string")throw new Error("Missing output "+item.path);exact(pin(raw),item,item.path);}
fs.mkdirSync(outputDir,{recursive:true});
for(const item of recipe.expected_outputs){const target=path.join(outputDir,item.path);fs.mkdirSync(path.dirname(target),{recursive:true});fs.writeFileSync(target,result.files[item.path],"utf8");}
process.stdout.write(JSON.stringify({status:"PASS",source_checks:163,findings:18,outputs:recipe.expected_outputs.length,source:pin(result.source),audit:pin(result.audit),search_rerun:false,native_executed:false})+"\n");
