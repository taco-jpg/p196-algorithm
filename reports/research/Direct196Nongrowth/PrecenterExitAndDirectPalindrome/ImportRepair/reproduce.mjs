import fs from "node:fs";
import path from "node:path";
const root=process.argv[2]||".";
const inputRaw=fs.readFileSync(path.join(root,"REPAIR_INPUTS.json"),"utf8");
const code=fs.readFileSync(path.join(root,"repair_imports.js"),"utf8");
const I=JSON.parse(inputRaw);
const {H,U}=new Function(I.hash_and_source_utils_raw+"return {H,U};")();
const manifest=JSON.parse(fs.readFileSync(path.join(root,"REPRODUCTION.json"),"utf8"));
for(const [raw,key] of [[code,"code"],[inputRaw,"input"]]){
  if(JSON.stringify(H.textPin(raw))!==JSON.stringify(manifest.execution_inputs[key]))throw new Error(key+" pin mismatch");
}
const repair=new Function(code+"\nreturn repairFoundationImports;")();
const a=repair(JSON.parse(inputRaw)),b=repair(JSON.parse(inputRaw));
if(U.json(a)!==U.json(b))throw new Error("two complete outputs differ");
for(const d of manifest.outputs){
  const raw=a.files[d.path];
  const pin=H.textPin(raw);
  if(pin.git_blob!==d.git_blob||pin.bytes!==d.bytes||pin.sha256!==d.sha256)throw new Error(d.path+" pin mismatch");
  const target=path.join(root,"replayed",d.path);
  fs.mkdirSync(path.dirname(target),{recursive:true});fs.writeFileSync(target,raw);
}
console.log(JSON.stringify({passed:true,checks:a.report.checks.length,findings:a.report.findings.length,two_exact:true,native:false,old_producers_executed:0}));
