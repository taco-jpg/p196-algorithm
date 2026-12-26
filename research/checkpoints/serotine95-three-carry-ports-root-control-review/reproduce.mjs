import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
const dir=path.dirname(fileURLToPath(import.meta.url)),read=n=>fs.readFileSync(path.join(dir,n),"utf8"),helper=read("evidence_utilities.js");
const U=new Function(helper+"\nreturn makeEvidenceUtilities;")()(),G=new Function(helper+"\nreturn defsGitBlob;")(),P=new Function(read("python_region_parser.js")+"\nreturn pythonRegions;")();
const manifest=JSON.parse(read("INPUT_MANIFEST.json"));let joined="";
for(const p of manifest.order){const s=read(p.path),b=U.utf8encode(s);if(b.length!==p.bytes||U.sha256(b)!==p.sha256||G(b,U)!==p.git_blob)throw Error("Input part mismatch: "+p.path);joined+=s;}
const b=U.utf8encode(joined);if(b.length!==manifest.combined.bytes||U.sha256(b)!==manifest.combined.sha256||G(b,U)!==manifest.combined.git_blob)throw Error("Joined input mismatch");
const result=new Function(read("review_controls.js")+"\nreturn reviewThreeCarryPorts;")()(JSON.parse(joined),U,G,P);
if(result.checks_failed||JSON.stringify(result)!==JSON.stringify(JSON.parse(read("COMBINED_REVIEW.json"))))throw Error("Control review reproduction failed");
console.log(JSON.stringify({status:result.status,passed:result.checks_passed,failed:result.checks_failed}));
