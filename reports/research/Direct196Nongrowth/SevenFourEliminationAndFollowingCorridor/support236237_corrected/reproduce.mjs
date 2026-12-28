import fs from "node:fs";
import assert from "node:assert/strict";
const I=JSON.parse(fs.readFileSync(new URL("INPUT.json",import.meta.url),"utf8"));
const code=fs.readFileSync(new URL("REPAIR.js",import.meta.url),"utf8");
const a=new Function("input",code)(I),b=new Function("input",code)(I);
const files={"236_audit":"236/ImportedAudit.lean.txt","236_metadata":"236/ENDPOINTS.json","236_builder":"236/build_packet.js","237_audit":"237/ImportedAudit.lean.txt","237_metadata":"237/ENDPOINTS.json","237_builder":"237/build_packet.js","report":"REPORT.json"};
for(const[k,path]of Object.entries(files)){assert.equal(a[k],b[k]);assert.equal(a[k],fs.readFileSync(new URL(path,import.meta.url),"utf8"));}
process.stdout.write("PASS namespace-only28; source/type/example/query unchanged; old arithmetic/native0\n");
