"use strict";
const fs=require("node:fs"),path=require("node:path");
const [root,out]=process.argv.slice(2);if(!root||!out)throw Error("usage: node REPRODUCE_INDEPENDENT.cjs PACKET REPORT.json");
const read=p=>fs.readFileSync(path.join(root,p),"utf8"),r=JSON.parse(read("INDEPENDENT_DATA_INPUT_RECIPE.json"));
const H=Function(read(r.helper)+"\nreturn ({fingerprint,canon,utf8,sha1bytes,sha256bytes,hashEntries,buildGitTree});")();
const files=Object.fromEntries(r.ordered_text_paths.map(p=>[p,read(p)]));
for(const x of r.inputs){const f=H.fingerprint(files[x.path]);for(const k of ["bytes","sha256","git_blob_sha1","mode"])if(f[k]!==x[k])throw Error("input mismatch "+x.path+" "+k);}
const verify=Function(read(r.checker)+"\nreturn verifyFifteenZeroCorrection;")();
const report=verify(files,H),s=JSON.stringify(report,null,2)+"\n";fs.writeFileSync(out,s);
if(report.failed.length||s!==read(r.expected_report))throw Error("current independent DATA mismatch");
process.stdout.write(JSON.stringify({check_count:report.check_count,failed:report.failed.length,byte_exact:true})+"\n");
