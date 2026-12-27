"use strict";
const fs = require("node:fs");
const path = require("node:path");
const vm = require("node:vm");
const [packet, output] = process.argv.slice(2);
if (!packet || !output) throw new Error("usage: node REPRODUCE_DATA.cjs REVIEW_PACKET OUTPUT_JSON");
const read = p => fs.readFileSync(path.join(packet,p),"utf8");
const recipe = JSON.parse(read("INDEPENDENT_DATA_INPUT_RECIPE.json"));
const box = vm.createContext({});
vm.runInContext(read(recipe.helper)+"\nthis.H={fingerprint,canon,buildGitTree,utf8,sha1bytes};",box);
vm.runInContext(read(recipe.checker)+"\nthis.verify=verifyMiddle9Independent;",box);
function loadRows(rows) {
 const out = {};
 for (const row of rows) {
  const body=read(row.file), pin=box.H.fingerprint(body);
  for (const key of ["bytes","sha256","git_blob_sha1"]) if (pin[key] !== row[key]) throw new Error("input binding mismatch: "+row.file+"/"+key);
  out[row.key]=body;
 }
 return out;
}
const input={files:loadRows(recipe.files),sidecar_files:loadRows(recipe.sidecar_files),evidence:JSON.parse(read(recipe.evidence))};
const report=box.verify(input,box.H);
fs.writeFileSync(output,JSON.stringify(report,null,2)+"\n");
if(report.failed!==0) process.exitCode=1;
