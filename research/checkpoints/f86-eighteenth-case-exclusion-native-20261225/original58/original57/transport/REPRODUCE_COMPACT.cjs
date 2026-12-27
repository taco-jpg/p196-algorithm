"use strict";
const fs=require("fs"),path=require("path");
const [packetArg,originalArg,outputArg]=process.argv.slice(2);
if(!packetArg||!originalArg||!outputArg)throw Error("usage: node REPRODUCE_COMPACT.cjs PACKET ORIGINAL51_CUSTODY OUTPUT_JSON");
const packet=path.resolve(packetArg),original=path.resolve(originalArg),output=path.resolve(outputArg);
function read(root,name,binary=false){if(name.startsWith("/")||name.includes("\\")||name.split("/").some(x=>["",".",".."].includes(x)))throw Error("unsafe input path");const p=path.join(root,name),st=fs.lstatSync(p);if(!st.isFile()||st.isSymbolicLink())throw Error("nonregular input");return fs.readFileSync(p,binary?undefined:"utf8");}
const recipe=JSON.parse(read(packet,"INPUT_RECIPE.json")),F={};
for(const n of recipe.packet_text_inputs)F[n]=read(packet,n);
F["ORIGINAL51_NEW_OBJECT.base64"]=read(original,recipe.external_binary.path,true).toString("base64");
const H=new Function(read(packet,"HASH_HELPERS.js")+";return {fingerprint,sha1bytes,sha256bytes,utf8,canon};")();
const C=new Function(F["COMPACT_PROJECTION_CODEC.js"]+";return {compactBase64Decode,compactBase64Encode,compactBytesFingerprint,compactUTF8,compactCRC32,gunzipCompactBounded,decodeCompactProjection};")();
const run=new Function(F["COMPACT_TRANSPORT_TESTS.js"]+";return runCompactTransportTests;")();
if(output.startsWith(packet+path.sep)||output.startsWith(original+path.sep))throw Error("Use a distinct output path");
const report=run(F,C,H),body=JSON.stringify(report,null,2)+"\n";
fs.writeFileSync(output,body);
const exact=body===read(packet,"DATA_REPORT.json");
process.stdout.write(JSON.stringify({status:report.status,checks:report.checks,failed:report.failed,exact_report:exact})+"\n");
if(report.failed||!exact)process.exitCode=1;
