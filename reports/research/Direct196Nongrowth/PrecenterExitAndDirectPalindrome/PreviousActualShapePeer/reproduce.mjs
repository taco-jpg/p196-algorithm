import fs from "node:fs";
import crypto from "node:crypto";
const EXPECTED = {
  "input": {
    "bytes": 1156641,
    "sha256": "319f6409028cc38a58acf858bd68075a3998f13d3916accd9e0e1fdd0b5bb04f",
    "git_blob": "850c7437401aea32c5ee0564a68141fc81d1f3af"
  },
  "checker": {
    "bytes": 29868,
    "sha256": "375fe97421bfe0d8c24fb1f2920e616dc0b0811a3ad711148996f0a421b5cc99",
    "git_blob": "d7b6e1772a789921b41bda1b809cd561cb45038e"
  },
  "report": {
    "bytes": 149606,
    "sha256": "aaae4aa120ff7e8400ba4223ce39eb29d2fe24242c9bc242bcd7ee9dc4db1af5",
    "git_blob": "7908949acb75591e5ce7a41eedbad677fda02c41"
  }
};
function pin(s){const b=Buffer.from(s,"utf8");return{bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length+"\0"),b])).digest("hex")};}
function verify(n,s,p){const q=pin(s);for(const k of["bytes","sha256","git_blob"])if(q[k]!==p[k])throw Error(n+" "+k+" mismatch");}
const [inputPath,checkerPath,reportPath,outPath]=process.argv.slice(2);
if(!inputPath||!checkerPath||!reportPath||!outPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_actual_centered_shape.js REPORT.json REPLAY.json");
const input=fs.readFileSync(inputPath,"utf8"),checker=fs.readFileSync(checkerPath,"utf8"),report=fs.readFileSync(reportPath,"utf8");
verify("input",input,EXPECTED.input);verify("checker",checker,EXPECTED.checker);verify("report",report,EXPECTED.report);
const out=new Function(checker+"\nreturn reviewActualCenteredShape;")()(JSON.parse(input));
if(out.report!==report)throw Error("Whole report differs");
const r=JSON.parse(out.report),receipt={schema:"p196-actual-centered-shape-independent-replay-v1",status:"PASS",whole_report_equal:true,checks:r.checks_passed,findings:r.findings_count,input:pin(input),checker:pin(checker),report:pin(report),native:0,author_builder:0,old_census:0};
fs.writeFileSync(outPath,JSON.stringify(receipt,null,2)+"\n");
process.stdout.write(JSON.stringify({status:"PASS",checks:receipt.checks,findings:receipt.findings,report:receipt.report})+"\n");
