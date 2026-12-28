import fs from "node:fs";
import crypto from "node:crypto";
import assert from "node:assert/strict";
const recipe=JSON.parse(fs.readFileSync("REPRODUCTION.json","utf8"));
const raw=p=>fs.readFileSync(p,"utf8"), json=p=>JSON.parse(raw(p));
function pin(s){const b=Buffer.from(s,"utf8");return {bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length+"\0"),b])).digest("hex")};}
for(const f of recipe.files){const p=pin(raw(f.path));for(const k of ["bytes","sha256","git_blob"])assert.equal(p[k],f[k],f.path+" "+k);}
const build=new Function(raw("BUILD.js")+"return buildSmall60Decomposition;")(),bi=json("BUILD_INPUT.json");
const a=build(bi),b=build(bi);assert.deepEqual(a,b);assert.equal(a.source,raw("HighSeventeenOneFiveTwoSmall.lean.txt"));assert.equal(a.audit,raw("ImportedAudit.lean.txt"));assert.equal(JSON.stringify(a.delta,null,2)+"\n",raw("EXACT_DELTA.json"));
const checker=new Function(raw("AUTHOR_CHECK.js")+"return checkSmall60Decomposition;")(),ai=json("AUTHOR_INPUT.json"),ra=checker(ai),rb=checker(ai);assert.deepEqual(ra,rb);assert.equal(JSON.stringify(ra,null,2)+"\n",raw("AUTHOR_REPORT.json"));
const transfer=json("linear/REPORT_PARTS.json"),whole=transfer.parts.map(p=>raw("linear/parts/"+p.path)).join("");
assert.deepEqual(pin(whole),transfer.whole);
const linear=new Function(raw("linear/CHECK.js")+"return runLinearAuthor;")()(json("linear/INPUT.json"));
assert.equal(JSON.stringify(linear,null,2)+"\n",whole);
console.log(JSON.stringify({status:"PASS_SOURCE_REPRODUCTION_NOT_NATIVE",author_checks:ra.check_count,linear_checks:linear.checks.length,new_helpers:13,core_omega:0,public_arities:[30,30],native:0,P196:"UNDECIDED"}));
