import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
import assert from "node:assert/strict";
const base=path.dirname(new URL(import.meta.url).pathname),read=n=>fs.readFileSync(path.join(base,n),"utf8");
const pin=s=>({bytes:Buffer.byteLength(s,"utf8"),sha256:crypto.createHash("sha256").update(s,"utf8").digest("hex")});
const receipt=JSON.parse(read("BUILD_RECEIPT.json")),code=read("build_namespace_successors.js"),input=read("COMPLETE_INPUT.json");
for(const k of["bytes","sha256"]){assert.equal(pin(code)[k],receipt.builder[k]);assert.equal(pin(input)[k],receipt.complete_input[k]);}
const one=new Function("input",code)(input),two=new Function("input",code)(input);
assert.equal(JSON.stringify(one),JSON.stringify(two));
for(const f of one.files)assert.equal(read(f.path),f.raw);
console.log(JSON.stringify({status:"PASS_PACKAGING_ONLY_NO_NATIVE_AUTHORITY",checks:one.checks,summaries:one.summaries}));
