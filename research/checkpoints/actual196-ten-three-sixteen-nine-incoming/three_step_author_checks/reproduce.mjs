import {readFileSync} from "node:fs";
import {execFileSync} from "node:child_process";
import {createHash} from "node:crypto";
import {fileURLToPath} from "node:url";
const here=n=>readFileSync(new URL(n,import.meta.url),"utf8"),root=fileURLToPath(new URL("../../../../",import.meta.url));
const H=s=>{const b=Buffer.from(s);return {bytes:b.length,sha256:createHash("sha256").update(b).digest("hex"),git_blob:createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length+"\0"),b])).digest("hex")};};
const M=JSON.parse(here("INPUT_REFERENCES.json")),F={};
for(const [k,r]of Object.entries(M.files)){
 if(!/^[0-9a-f]{40}$/.test(r.commit)||r.path.includes(":")||r.path.split("/").some(x=>!x||x==="."||x===".."||x===".git"))throw Error("Invalid reference");
 const oid=execFileSync("git",["-C",root,"rev-parse",r.commit+":"+r.path],{encoding:"utf8"}).trim();
 const text=execFileSync("git",["-C",root,"show",r.commit+":"+r.path],{encoding:"utf8",maxBuffer:4*1024*1024});
 if(oid!==r.git_blob||JSON.stringify(H(text))!==JSON.stringify({bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}))throw Error("Input "+k);
 F[k]=text;
}
const binding=here("../THREE_STEP_API_BINDINGS.json");if(JSON.stringify(H(binding))!==JSON.stringify(M.bindings_pin))throw Error("Binding");
const I={...M.evidence,baseline:F.baseline,baseline_audit:F.baseline_audit,source:F.source,audit:F.audit,delta:JSON.parse(F.delta),bindings:JSON.parse(binding),core_files:{"sources/TenThreeSixteenNineIncoming.lean.txt":F.source,"sources/ImportedAudit.lean.txt":F.audit,"THREE_STEP_PATCH_FRAMES.json":F.delta,"THREE_STEP_RESEARCH_OBLIGATIONS.md":F.obligations}};
const result=Function(here("check_source.js")+"\nreturn checkThreeStep;")()(I,H);
if(JSON.stringify(result)!==JSON.stringify(JSON.parse(here("../THREE_STEP_AUTHOR_CHECKS.json"))))throw Error("Saved checks");
console.log(JSON.stringify(result));
