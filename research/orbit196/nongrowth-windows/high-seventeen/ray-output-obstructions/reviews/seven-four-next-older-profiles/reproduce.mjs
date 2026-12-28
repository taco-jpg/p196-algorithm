import fs from "node:fs/promises";
import path from "node:path";
import crypto from "node:crypto";
const dir=process.argv[2]||".";
const read=name=>fs.readFile(path.join(dir,name),"utf8");
const pin=raw=>{const b=Buffer.from(raw,"utf8");return{bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length+String.fromCharCode(0)),b])).digest("hex")};};
const recipe=JSON.parse(await read("REPRODUCTION.json")),raws={};
for(const f of recipe.members){const raw=await read(f.path),got=pin(raw);for(const k of["bytes","sha256","git_blob"])if(got[k]!==f[k])throw Error("pin mismatch "+f.path+" "+k);raws[f.path]=raw;}
const check=new Function("input",raws["INDEPENDENT_CHECKER.js"]);
const first=check(raws["COMPLETE_INPUT.json"]),second=check(raws["COMPLETE_INPUT.json"]);
if(first!==second||first!==raws["INDEPENDENT_REPORT.json"])throw Error("whole report mismatch");
const r=JSON.parse(first);
process.stdout.write(JSON.stringify({status:r.status,checks:r.checks,findings:r.findings,typed_arguments:r.typed_arguments,two_whole_reports_equal:true,native:0})+"\n");
