"use strict";
const fs=require("node:fs"),path=require("node:path");
const [root,out]=process.argv.slice(2);if(!root||!out)throw Error("usage: node CURRENT_CONTEXT_REPRODUCE_DATA.cjs PACKET REPORT.json");
const read=p=>fs.readFileSync(path.join(root,p),"utf8"),recipe=JSON.parse(read("CURRENT_CONTEXT_DATA_INPUT_RECIPE.json"));
const H=Function(read(recipe.helper)+"\nreturn ({fingerprint,canon,utf8,sha1bytes,sha256bytes,hashEntries,buildGitTree});")();
const files=Object.fromEntries(recipe.ordered_text_paths.map(p=>[p,read(p)]));
for(const r of recipe.inputs){const got=H.fingerprint(files[r.path]);for(const k of ["bytes","sha256","git_blob_sha1","mode"])if(got[k]!==r[k])throw Error("input fingerprint "+r.path+" "+k);}
const verify=Function(read(recipe.checker)+"\nreturn verifyFourteen62NormalizedContext;")();
const report=verify(files,H),text=JSON.stringify(report,null,2)+"\n";fs.writeFileSync(out,text);
if(report.failed.length)throw Error("current context DATA failures");
if(text!==read(recipe.expected_report))throw Error("sealed report differs");
process.stdout.write(JSON.stringify({status:report.status,check_count:report.check_count,failed:report.failed.length,byte_exact:true})+"\n");
