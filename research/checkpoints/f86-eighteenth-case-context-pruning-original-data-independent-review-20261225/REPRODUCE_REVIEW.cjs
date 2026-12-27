"use strict";
const fs=require("fs"),path=require("path"),vm=require("vm");
const dir=process.argv[2],out=process.argv[3];
if(!dir||!out)throw Error("Usage: node REPRODUCE_REVIEW.cjs REVIEW_PACKET OUTPUT_JSON");
const read=p=>fs.readFileSync(path.join(dir,p),"utf8"),parse=p=>JSON.parse(read(p));
const H=vm.runInNewContext(read("HASH_HELPERS.js")+"\n({fingerprint,canon,utf8,sha1bytes,sha256bytes,hashEntries,buildGitTree})");
const binding=parse("INPUT_BINDINGS.json");
for(const row of binding.rows){const p=H.fingerprint(read(row.path));for(const k of ["bytes","sha256","git_blob_sha1","mode"])if(p[k]!==row[k])throw Error("Input mismatch "+row.path+" "+k);}
const files=Object.fromEntries(binding.candidate_files.map(p=>[p,read("inputs/candidate/"+p)]));
const reference=Object.fromEntries(binding.reference_files.map(p=>[p,read("inputs/reference/"+p)]));
const verify=vm.runInNewContext(read("INDEPENDENT_DATA_CHECKER.js")+"\nverifyCase59TwoLiteralPort");
const report=verify({files,reference,original:read("inputs/ORIGINAL_VERIFIER.js"),current_controller:read("inputs/CURRENT_CONTROLLER.txt"),git:parse("ACTUAL_GIT_INPUTS.json"),later_controls:parse("LATER_CONTROL_BINDING.json")},H);
const text=JSON.stringify(report,null,2)+"\n";
if(text!==read("INDEPENDENT_DATA_CHECKS.json"))throw Error("Report mismatch");
fs.writeFileSync(out,text);
if(report.failed.length)throw Error("Bounded review failed");

