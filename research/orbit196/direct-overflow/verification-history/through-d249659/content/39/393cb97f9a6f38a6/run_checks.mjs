// Metadata and bounded arithmetic only. This program never invokes Lean or a native proof gate.
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
const root=path.resolve(path.dirname(fileURLToPath(import.meta.url)),"..");
const read=p=>fs.readFileSync(path.join(root,p),"utf8");
const H=new Function(read("author/checksum.js"))();
const manifest=JSON.parse(read("author/inputs_manifest.json"));
const exact=d=>{const s=read(d.path),p=H.pin(s);for(const k of["bytes","sha256","git_blob"])if(p[k]!==d[k])throw Error("Input identity mismatch: "+d.path+" "+k);return s;};
const input=Object.fromEntries(Object.entries(manifest.inputs).map(([k,d])=>[k,exact(d)]));
input.donor_sources=Object.fromEntries(Object.entries(manifest.donor_sources).map(([k,d])=>[k,exact(d)]));
const check=new Function(read("author/check_author.js"))();
const report=check(input,H.pin),body=JSON.stringify(report,null,2)+"\n";
if(body!==read("author/checks.json"))throw Error("Reproduced author report differs");
process.stdout.write(JSON.stringify({status:report.status,passed:report.passed,failed:report.failed,native_actions:0})+"\n");
if(report.failed)process.exitCode=1;
