import fs from "node:fs";
const read = n => fs.readFileSync(new URL(n,import.meta.url),"utf8");
const H = new Function(read("hash_helpers.js")+";return H;")();
const check = new Function(read("check_source.js")+";return checkSource;")();
const I = JSON.parse(read("AUTHOR_INPUTS.json"));
const out = check(I,H);
const extra = [];
for(const [n,s] of Object.entries(I.originSources)){
 const p=I.dependencies.literal_donor_sources[n];
 extra.push(["bytes","git_blob","sha256"].every(k=>H(s)[k]===p[k]));
}
for(const [n,v] of Object.entries(I.donors))extra.push(I.originSources[v.source].includes(v.text.trimEnd()+"\n"));
if(out.checks_failed||extra.some(x=>!x))throw Error("Source or literal-origin verification failed");
process.stdout.write(JSON.stringify({source_api:out.checks_passed,literal_origins:extra.length,failures:0,native_acceptance:false})+"\n");
