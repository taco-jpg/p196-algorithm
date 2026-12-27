import fs from "node:fs/promises";
import path from "node:path";
import assert from "node:assert/strict";
import {createHash} from "node:crypto";
const root=process.argv[2]??".";
const read=n=>fs.readFile(path.join(root,n),"utf8");
const manifest=JSON.parse(await read("INPUTS_MANIFEST.json"));
const pin=s=>{const b=Buffer.from(s,"utf8");return {bytes:b.length,sha256:createHash("sha256").update(b).digest("hex"),git_blob:createHash("sha1").update(Buffer.from("blob "+b.length+"\\0".replace("\\0","\0"))).update(b).digest("hex")};};
const verify=(s,p)=>{const q=pin(s);for(const k of ["bytes","sha256","git_blob"])assert.equal(q[k],p[k],k);};
const code=await read("CHECK.js");verify(code,manifest.code);
let raw="";
for(const p of manifest.parts){const s=await read(p.name);verify(s,p);raw+=s;}
verify(raw,manifest.whole_computed_only);
const input=JSON.parse(raw),result=new Function(code+";return review;")()(input);
const output=JSON.stringify(result,null,2)+"\n";
assert.equal(output,await read("REPORT.json"),"whole independent report");
process.stdout.write(JSON.stringify({status:result.status,checks:result.checks_passed,findings:result.findings_count,graph_reruns:0,old_census_reruns:0,native_runs:0,report_sha256:pin(output).sha256})+"\n");
