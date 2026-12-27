"use strict";
const fs=require("fs"),path=require("path"),vm=require("vm");
const root=path.resolve(process.argv[2]||__dirname),out=process.argv[3];
if(!out)throw new Error("Usage: node REPRODUCE_REVIEW.cjs REVIEW_PACKET OUTPUT_JSON");
const read=p=>fs.readFileSync(path.join(root,p),"utf8"),recipe=JSON.parse(read("INPUT_RECIPE.json"));
const realm=vm.createContext({});
vm.runInContext(read("REVIEWED_HASH_HELPERS.js")+"\nthis.H={fingerprint,canon,utf8,sha1bytes,sha256bytes,buildGitTree,hashEntries};",realm);
vm.runInContext(read("INDEPENDENT_DATA_CHECKER.js")+"\nthis.verify=verifyFourteen62Controls;",realm);
const files={},context_files={};
for(const r of recipe.gate_texts){const s=read(r.packet_file),f=realm.H.fingerprint(s);for(const k of ["bytes","sha256","git_blob_sha1","mode"])if(f[k]!==r[k])throw new Error("Gate input mismatch "+r.path+" "+k);files[r.path]=s;}
for(const r of recipe.context_texts){const s=read(r.packet_file),f=realm.H.fingerprint(s);for(const k of ["bytes","sha256","git_blob_sha1","mode"])if(f[k]!==r[k])throw new Error("Context input mismatch "+r.path+" "+k);context_files[r.path]=s;}
const I={files,context_files,evidence:JSON.parse(read(recipe.evidence_file)),author_gate_reproduction:recipe.author_gate_reproduction,author_context_reproduction:recipe.author_context_reproduction};
const report=realm.verify(I,realm.H),text=JSON.stringify(report,null,2)+"\n";
fs.writeFileSync(out,text);
if(text!==read(recipe.expected_report.file))throw new Error("Whole independent report differs");
if(report.failed_count!==0)throw new Error("Independent DATA failures");
process.stdout.write(JSON.stringify({status:report.status,checks:report.check_count,failed:report.failed_count,whole_report_equal:true})+"\n");
