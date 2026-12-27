"use strict";
const fs=require("fs"),path=require("path");
const [transportArg,authorityArg,reviewArg,outputArg]=process.argv.slice(2);
if(!transportArg||!authorityArg||!reviewArg||!outputArg)throw Error("usage: node REPRODUCE_DATA.cjs TRANSPORT_PACKET AUTHORITY_PACKET REVIEW_PACKET OUTPUT_JSON");
const transport=path.resolve(transportArg),authorityRoot=path.resolve(authorityArg),review=path.resolve(reviewArg),output=path.resolve(outputArg);
function read(root,name){if(name.startsWith("/")||name.includes("\\")||name.split("/").some(x=>["",".",".."].includes(x)))throw Error("unsafe DATA path");const p=path.join(root,name),st=fs.lstatSync(p);if(!st.isFile()||st.isSymbolicLink())throw Error("nonregular DATA input");return fs.readFileSync(p,"utf8");}
if([transport,authorityRoot,review].some(p=>output.startsWith(p+path.sep)))throw Error("Use a distinct output path");
const recipe=JSON.parse(read(review,"DATA_INPUT_RECIPE.json")),files={},authority={};
for(const p of recipe.transport_paths)files[p]=read(transport,p);
for(const p of recipe.authority_paths)authority[p]=read(authorityRoot,p);
const H=new Function(files["HASH_HELPERS.js"]+";return {fingerprint,canon};")();
const verify=new Function(read(review,"INDEPENDENT_DATA_CHECKER.js")+";return verifyCompactWorkflowUnit;")();
const report=verify({files,authority,baseline:JSON.parse(read(review,"BASELINE_DATA_INPUTS.json")),git:JSON.parse(read(review,"RAW_GIT_EVIDENCE.json"))},H),body=JSON.stringify(report,null,2)+"\n";
fs.writeFileSync(output,body);const exact=body===read(review,"INDEPENDENT_DATA_REPORT.json");
process.stdout.write(JSON.stringify({checks:report.checks,failed:report.failed,exact_report:exact})+"\n");if(report.failed||!exact)process.exitCode=1;
