"use strict";
const fs=require("fs"),path=require("path");
const [packet,review,out]=process.argv.slice(2);
if(!packet||!review||!out)throw Error("Usage: node REPRODUCE_REVIEW.cjs CANDIDATE_PACKET REVIEW_PACKET OUTPUT_JSON");
const read=p=>fs.readFileSync(path.join(review,p),"utf8"),parse=p=>JSON.parse(read(p));
const recipe=parse("REVIEW_INPUT_BINDINGS.json"),files={};
const H=new Function(read("DATA_HASH_HELPERS.js")+"\nreturn {fingerprint,canon,utf8,sha1bytes,sha256bytes,hashEntries,buildGitTree};")();
for(const row of recipe.files){const body=fs.readFileSync(path.join(packet,row.path),"utf8"),actual=H.fingerprint(body);for(const k of ["bytes","sha256","git_blob_sha1","mode"])if(actual[k]!==row[k])throw Error("Input fingerprint differs: "+row.path+" "+k);files[row.path]=body;}
const git=Object.fromEntries(Object.entries(recipe.git).map(([k,p])=>[k,parse(p)]));
const verify=new Function(read("INDEPENDENT_DATA_CHECKER.js")+"\nreturn verifyCase59Independent;")();
const report=verify({files,git,coverage:parse(recipe.whole_read_coverage_file),author_report:parse(recipe.author_report),seal_report:parse(recipe.seal_report)},H);
const text=JSON.stringify(report,null,2)+"\n";fs.writeFileSync(out,text);
if(text!==read("INDEPENDENT_DATA_CHECKS.json"))throw Error("Independent report differs");
const schema=new Function(read("VERIFY_FINAL_REVIEW_SCHEMA.js")+"\nreturn verifyCase59ReviewSchema;")()(parse("INDEPENDENT_CONTROL_REVIEW.json"),files,git,H);
if(JSON.stringify(schema,null,2)+"\n"!==read("REVIEW_SCHEMA_CHECKS.json"))throw Error("Schema report differs");
if(report.failed.length||schema.failed.length)process.exitCode=1;
console.log(JSON.stringify({independent:report.check_count,schema:schema.check_count,failed:report.failed.length+schema.failed.length,byte_exact:true}));
