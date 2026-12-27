"use strict";
const fs=require("fs"),path=require("path");
const [packetArg,reviewArg,outputArg]=process.argv.slice(2);
if(!packetArg||!reviewArg||!outputArg)throw Error("usage: node REPRODUCE_DATA.cjs PACKET REVIEW_PACKET OUTPUT_JSON");
const packet=path.resolve(packetArg),review=path.resolve(reviewArg),output=path.resolve(outputArg);
function read(root,name){if(name.startsWith("/")||name.includes("\\")||name.split("/").some(x=>["",".",".."].includes(x)))throw Error("unsafe DATA path");const p=path.join(root,name),s=fs.lstatSync(p);if(!s.isFile()||s.isSymbolicLink())throw Error("nonregular DATA input");return fs.readFileSync(p,"utf8");}
const recipe=JSON.parse(read(review,"DATA_INPUT_RECIPE.json")),files={};
for(const name of recipe.candidate_text_paths)files[name]=read(packet,name);
const H=new Function(read(review,"INDEPENDENT_HASH_HELPERS.js")+";return {fingerprint,canon,utf8,sha1bytes,sha256bytes,buildGitTree};")();
const verify=new Function(read(review,"INDEPENDENT_DATA_CHECKER.js")+";return verifyIndependentCarry57;")();
const input={files,git:JSON.parse(read(review,"ACTUAL_GIT_EVIDENCE.json")),coverage:JSON.parse(read(review,"WHOLE_CURRENT_BODY_COVERAGE.json")),author_reproduction:JSON.parse(read(review,"AUTHOR_DATA_REPRODUCTION.json"))};
if(output===path.join(review,"INDEPENDENT_DATA_REPORT.json")||output.startsWith(packet+path.sep))throw Error("Use a distinct reproduction output path");
const report=verify(input,H),body=JSON.stringify(report,null,2)+"\n";
fs.writeFileSync(output,body);
const expected=read(review,"INDEPENDENT_DATA_REPORT.json");
process.stdout.write(JSON.stringify({checks:report.checks,failed:report.failed,exact_report:body===expected,output})+"\n");
if(report.failed||body!==expected)process.exitCode=1;
