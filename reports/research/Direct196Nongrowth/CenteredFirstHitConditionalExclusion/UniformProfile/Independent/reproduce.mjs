import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
const EXPECTED = {
  "layout": {
    "bytes": 1079,
    "sha256": "ad37aa1283cf61a71048ffd981a7c4a97b8d4461e1bdc01666bbdf3e3ca2ec4a",
    "git_blob": "cf4d54ac1577c3c24a72f2e401a5111a9451a923"
  },
  "checker": {
    "bytes": 35065,
    "sha256": "a091707a7728c2f92d90e77d41e45eeecbd461f43bb51e9c101ce366f33469e9",
    "git_blob": "c1247cf57dc38a660d62151cdec525daf9734eda"
  },
  "report": {
    "bytes": 1003633,
    "sha256": "b061cce0455c2d046d185dd8d4647657ed549164e86b6f7ba6fea87c28bf2e26",
    "git_blob": "aae4d4f9c9de856c001ee021b55f713a7340f791"
  }
};
function pin(s) { const b=Buffer.from(s,"utf8"); return {bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length+"\0"),b])).digest("hex")}; }
function assertPin(label,raw,p) {const got=pin(raw);for(const k of["bytes","sha256","git_blob"])if(got[k]!==p[k])throw Error(label+" "+k+" mismatch");return got;}
const [layoutPath,checkerPath,expectedPath,outPath]=process.argv.slice(2);
if(!layoutPath||!checkerPath||!expectedPath||!outPath)throw Error("Usage: node reproduce.mjs INPUT_LAYOUT.json review_uniform_centered_leaf.js REPORT.json REPLAY.json");
const layoutRaw=fs.readFileSync(layoutPath,"utf8"),checkerRaw=fs.readFileSync(checkerPath,"utf8"),expectedRaw=fs.readFileSync(expectedPath,"utf8");
assertPin("input layout",layoutRaw,EXPECTED.layout);assertPin("checker",checkerRaw,EXPECTED.checker);assertPin("expected report",expectedRaw,EXPECTED.report);
const layout=JSON.parse(layoutRaw),directory=path.dirname(path.resolve(layoutPath));
const inputRaw=layout.parts.map(p=>{const raw=fs.readFileSync(path.join(directory,p.path),"utf8");assertPin(p.path,raw,p);return raw;}).join("");
assertPin("complete joined input",inputRaw,layout.whole);
const out=new Function(checkerRaw+"\nreturn reviewUniformCenteredLeaf;")()(JSON.parse(inputRaw));
if(out.report!==expectedRaw)throw Error("Complete independent report differs");
const r=JSON.parse(out.report),receipt={schema:"p196-independent-uniform-centered-whole-replay-v1",status:"PASS",complete_report_equal:true,input:pin(inputRaw),checker:pin(checkerRaw),report:pin(out.report),checks:r.checks_passed,findings:r.findings_count,host_code_only:true,Lean_native:0,author_builder:0,Root_producer:0};
fs.writeFileSync(outPath,JSON.stringify(receipt,null,2)+"\n");
process.stdout.write(JSON.stringify({status:"PASS",checks:r.checks_passed,findings:r.findings_count,report:receipt.report})+"\n");
