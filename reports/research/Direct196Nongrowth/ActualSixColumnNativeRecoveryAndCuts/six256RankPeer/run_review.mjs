import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
const root=path.dirname(fileURLToPath(import.meta.url));
const read=p=>fs.readFileSync(path.join(root,p),"utf8");
const manifest=JSON.parse(read("reproduction.json"));
const byBlob=new Map(manifest.files.map(f=>[f.pin.git_blob,f.path]));
const readBlob=sha=>{const p=byBlob.get(sha);if(!p)throw Error("Missing blob "+sha);return read(p);};
const utilities=read("context/utilities.js");
const {H,U}=new Function(utilities+";return {H,U};")();
function verify(raw,pin){
 const got=H.textPin(raw);
 for(const k of ["bytes","sha256","git_blob"])if(got[k]!==pin[k])throw Error("Pin mismatch "+k+" "+pin.git_blob);
 return raw;
}
function reconstruct(file){
 const m=JSON.parse(read(file));
 const raw=m.parts.slice().sort((a,b)=>a.index-b.index).map(p=>verify(readBlob(p.pin.git_blob),p.pin)).join("");
 return verify(raw,m.whole_computed);
}
const input=reconstruct("review/input-parts.json");
const expected=reconstruct("review/report-parts.json");
if(process.argv.includes("--compare")){
 const checker=read("review/checker.js");
 const report=new Function(checker+";return review;")()(JSON.parse(input),H,U);
 const actual=JSON.stringify(report,null,2)+"\n";
 if(actual!==expected)throw Error("Independent report differs");
 process.stdout.write(JSON.stringify({status:report.status,summary:report.summary},null,2)+"\n");
}else{
 process.stdout.write(JSON.stringify({
  status:"SAVED_ARTIFACT_RECONSTRUCTION_ONLY",
  input:H.textPin(input),report:H.textPin(expected),
  comparisonExecuted:false,
  note:"Pass --compare only when a new comparison is explicitly authorized. This supplied runner was not executed by reviewer387."
 },null,2)+"\n");
}
