import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
const dir=path.dirname(fileURLToPath(import.meta.url)),read=p=>fs.readFileSync(path.join(dir,p),"utf8");
const helpers=read("evidence_utilities.js"),U=new Function(helpers+"\nreturn makeEvidenceUtilities;")()(),G=new Function(helpers+"\nreturn defsGitBlob;")(),P=new Function(read("python_region_parser.js")+"\nreturn pythonRegions;")();
const pin=s=>{const b=U.utf8encode(s);return{bytes:b.length,sha256:U.sha256(b),git_blob:G(b,U)}};
const manifest=JSON.parse(read("INPUT_MANIFEST.json"));let all="";for(const p of manifest.parts){const s=read(p.path),q=pin(s);for(const k of Object.keys(q))if(q[k]!==p[k])throw Error(p.path+" "+k);all+=s;}const q=pin(all);for(const k of Object.keys(q))if(q[k]!==manifest.whole[k])throw Error("whole "+k);
const result=new Function(read("review_controls.js")+"\nreturn reviewRecoveredSix;")()(JSON.parse(all),U,G,P);if(JSON.stringify(result)!==JSON.stringify(JSON.parse(read("COMBINED_REVIEW.json"))))throw Error("Result differs");if(result.checks_failed)throw Error("Review blocked");console.log(JSON.stringify({status:result.status,checks_passed:result.checks_passed,checks_failed:result.checks_failed}));
