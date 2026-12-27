"use strict";
const fs=require("fs"),path=require("path");
const root=process.argv[2],out=process.argv[3];
if(!root||!out)throw new Error("Usage: node REPRODUCE_CONTEXT_DATA.cjs REVIEW_PACKET REPORT");
const read=p=>fs.readFileSync(path.join(root,p),"utf8"),recipe=JSON.parse(read("INPUT_RECIPE.json"));
const H=Function(read("HASH_HELPERS.js")+"\nreturn {fingerprint,canon};")();
for(const r of recipe.input_rows){const p=H.fingerprint(read(r.path));for(const k of ["bytes","sha256","git_blob_sha1","mode"])if(p[k]!==r[k])throw new Error("Input identity: "+r.path);}
const map=recipe.input_mapping,I={locator:map.locator,partial_bodies:{},references:{},accepted_manifest:read(map.accepted_manifest),accepted_graph:JSON.parse(read(map.accepted_graph))};
for(const [k,p]of Object.entries(map.partial_bodies))I.partial_bodies[k]=read(p);
for(const [k,p]of Object.entries(map.references))I.references[k]=read(p);
const check=Function(read("INDEPENDENT_CONTEXT_DATA_CHECKER.js")+"\nreturn verifyCase39PreparedContext;")();
const report=check(I,H);
fs.writeFileSync(out,H.canon(report)+"\n");
process.stdout.write(JSON.stringify({status:report.status,checks:report.check_count,failed:report.failed.length})+"\n");
if(report.failed.length)process.exitCode=1;
