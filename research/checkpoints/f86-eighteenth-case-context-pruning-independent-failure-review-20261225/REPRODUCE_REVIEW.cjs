"use strict";
const fs=require("fs"),path=require("path"),vm=require("vm");
const dir=process.argv[2],out=process.argv[3];
if(!dir||!out)throw Error("Usage: node REPRODUCE_REVIEW.cjs REVIEW_PACKET OUTPUT_JSON");
const read=p=>fs.readFileSync(path.join(dir,p),"utf8"),j=p=>JSON.parse(read(p));
const H=vm.runInNewContext(read("HASH_HELPERS.js")+"\n({fingerprint,canon,utf8,sha1bytes,sha256bytes,hashEntries,buildGitTree})");
for(const r of j("REVIEW_INPUT_BINDINGS.json").rows){const p=H.fingerprint(read(r.path));for(const k of ["bytes","sha256","git_blob_sha1","mode"])if(p[k]!==r[k])throw Error("Input mismatch: "+r.path+" "+k);}
const recipe=j("DATA_INPUT_RECIPE.json"),files=Object.fromEntries(recipe.input_paths.map(p=>[p,read(p)]));
const verify=vm.runInNewContext(read("VERIFY_CONTEXT_TIMEOUT_EVIDENCE.js")+"\nverifyCaseContextTimeoutEvidence");
const report=verify(files,H),text=JSON.stringify(report,null,2)+"\n";
if(text!==read("INDEPENDENT_DATA_CHECKS.json"))throw Error("Report mismatch");
fs.writeFileSync(out,text);
if(report.failed.length)throw Error("Failure evidence checks rejected");

