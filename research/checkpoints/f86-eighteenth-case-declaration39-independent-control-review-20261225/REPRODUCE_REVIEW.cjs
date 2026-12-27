"use strict";
const fs=require("fs"),path=require("path"),vm=require("vm");
const [packet,out]=process.argv.slice(2);
if(!packet||!out)throw Error("Usage: node REPRODUCE_REVIEW.cjs PACKET REPORT_JSON");
const read=p=>fs.readFileSync(path.join(packet,p),"utf8");
const recipe=JSON.parse(read("REVIEW_INPUT_RECIPE.json"));
const H=vm.runInNewContext(read(recipe.hash_helpers)+"\n({fingerprint,canon,utf8,sha1bytes,sha256bytes,hashEntries,buildGitTree})");
const verify=vm.runInNewContext(read(recipe.checker)+"\nverifyDeclaration39Controls");
const files=Object.fromEntries(recipe.ordered_paths.map(p=>[p,read(path.join(recipe.candidate_prefix,p))]));
const report=verify({files,rows:JSON.parse(read(recipe.rows_file)),evidence:JSON.parse(read(recipe.evidence_file))},H);
const text=H.canon(report)+"\n";fs.writeFileSync(out,text);
if(text!==read(recipe.expected_report))throw Error("Exact independent DATA report differs");
if(report.failed.length)process.exitCode=1;
console.log(JSON.stringify({status:report.status,check_count:report.check_count,failed:report.failed.length,exact_saved_report:true}));

