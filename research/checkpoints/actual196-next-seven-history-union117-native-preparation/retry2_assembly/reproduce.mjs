import {readFileSync} from "node:fs";
import {execFileSync} from "node:child_process";
import {createHash} from "node:crypto";
import {fileURLToPath} from "node:url";
const here=n=>readFileSync(new URL(n,import.meta.url),"utf8"),root=fileURLToPath(new URL("../../../../",import.meta.url));
const H=s=>{const b=Buffer.from(s);return {bytes:b.length,sha256:createHash("sha256").update(b).digest("hex"),git_blob:createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length+"\0"),b])).digest("hex")};};
const M=JSON.parse(here("INPUT_REFERENCES.json")),I={...M.evidence,before:{},after:{}};
function get(r){
 if(!/^[0-9a-f]{40}$/.test(r.commit)||r.path.includes(":")||r.path.split("/").some(x=>!x||x==="."||x===".."||x===".git"))throw Error("Invalid reference");
 const oid=execFileSync("git",["-C",root,"rev-parse",r.commit+":"+r.path],{encoding:"utf8"}).trim();
 const text=execFileSync("git",["-C",root,"show",r.commit+":"+r.path],{encoding:"utf8",maxBuffer:8*1024*1024});
 if(oid!==r.git_blob||JSON.stringify(H(text))!==JSON.stringify({bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}))throw Error("Input identity");
 return text;
}
for(const side of ["before","after"])for(const [name,r]of Object.entries(M[side]))I[side][name]=get(r);
I.delta=JSON.parse(I.after["CONTROL_DELTA.json"]);
const runner=Function(here("check_retry.js")+"\n"+here("check_parent_normalization.js")+"\nreturn {checkRetry2,checkParentNormalization};")();
const result=runner.checkRetry2(I,H);if(JSON.stringify(result)!==JSON.stringify(JSON.parse(here("../AUTHOR_CHECKS.json"))))throw Error("Saved author checks");
const recordText=here(M.parent_normalization_file);if(JSON.stringify(H(recordText))!==JSON.stringify(M.parent_normalization_pin))throw Error("Normalization pin");
const parent=runner.checkParentNormalization({record:JSON.parse(recordText),parent_scope:get(M.actual_parent_scope),baseline_scope:I.before["scope.json"],current_scope:I.after["scope.json"],delta:I.delta},H);
if(JSON.stringify(parent)!==JSON.stringify(JSON.parse(here("PARENT_NORMALIZATION_CHECKS.json"))))throw Error("Saved normalization checks");
console.log(JSON.stringify({author:result,parent_normalization:parent}));
