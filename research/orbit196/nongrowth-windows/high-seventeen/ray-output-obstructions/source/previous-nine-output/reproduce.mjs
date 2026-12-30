import fs from "node:fs/promises";
import path from "node:path";
import crypto from "node:crypto";
const dir=process.argv[2]||".";
const read=name=>fs.readFile(path.join(dir,name),"utf8");
const pin=raw=>{const b=Buffer.from(raw,"utf8");return {bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length+String.fromCharCode(0)),b])).digest("hex")};};
const recipe=JSON.parse(await read("REPRODUCTION.json"));
const files=new Map();
for(const member of recipe.members){
 const raw=await read(member.path),got=pin(raw);
 for(const key of ["bytes","sha256","git_blob"])if(got[key]!==member[key])throw Error("pin mismatch "+member.path+" "+key);
 files.set(member.path,raw);
}
const manifest=JSON.parse(files.get("AUTHOR_INPUT_PARTS.json"));
const byBlob=new Map(recipe.members.map(m=>[m.git_blob,m.path]));
const inputRaw=manifest.parts.map(p=>files.get(byBlob.get(p.git_blob))).join("");
const whole=pin(inputRaw);
for(const key of ["bytes","sha256","git_blob"])if(whole[key]!==manifest.whole[key])throw Error("whole input mismatch "+key);
const built=new Function("input",files.get("build_source.js"))(files.get("BUILD_INPUTS.json"));
for(const [key,file]of [["source","PreviousNineOutputObstructions.lean"],["audit","ImportedAudit.lean"],["metadata","ENDPOINTS.json"]])
 if(built[key]!==files.get(file))throw Error("current construction mismatch "+key);
const check=new Function("input",files.get("AUTHOR_CHECKER.js"));
const first=check(inputRaw),second=check(inputRaw);
if(first!==second||first!==files.get("AUTHOR_REPORT.json"))throw Error("complete author reports differ");
const result=JSON.parse(first);
process.stdout.write(JSON.stringify({status:result.status,checks:result.checks,findings:result.findings,current_build_equal:true,two_reports_equal:true,native:0})+"\n");
