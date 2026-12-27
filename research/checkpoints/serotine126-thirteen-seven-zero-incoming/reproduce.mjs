import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
const root=path.dirname(fileURLToPath(import.meta.url));const read=n=>fs.readFileSync(path.join(root,n),"utf8");
const U=new Function("return "+read("evidence_utils.js"))();const M=JSON.parse(read("AUTHOR_INPUTS_MANIFEST.json"));
const verify=(s,p)=>{const q=U.pin(s);for(const k of ["bytes","sha256","git_blob_sha1"])if(q[k]!==p[k])throw Error("pin "+k);};
let full="";for(const p of M.ordered_parts){const t=read(p.path);verify(t,p);full+=t;}verify(full,M.concatenated_json);verify(read("check_source.js"),M.checker);verify(read("evidence_utils.js"),M.utility);
const checker=new Function("return "+read("check_source.js"))();const out=JSON.stringify(checker(JSON.parse(full),U),null,2)+"\n";if(out!==read("AUTHOR_CHECKS.json"))throw Error("serialized result differs");verify(out,M.expected_checks);const r=JSON.parse(out);if(r.checks_failed)throw Error("static failures");process.stdout.write(JSON.stringify({checks_passed:r.checks_passed,checks_failed:r.checks_failed,exact_serialized_reproduction:true,native_acceptance:false})+"\n");
