import fs from "node:fs";
import path from "node:path";
const dir=path.resolve(process.argv[2]||".");
const read=n=>fs.readFileSync(path.join(dir,n),"utf8");
const code=read("build_small_following.js");
const a=new Function("INPUT",code)(JSON.parse(read("BUILD_INPUTS.json")));
const b=new Function("INPUT",code)(JSON.parse(read("BUILD_INPUTS.json")));
const files={
  "generic_source": "generic/GroupThreeCutEightMatchedFollowing.lean.txt",
  "generic_audit": "generic/ImportedAudit.lean.txt",
  "generic_metadata": "generic/ENDPOINTS.json",
  "actual_source": "actual/ActualElevenOlderThirdSmallFollowing.lean.txt",
  "actual_audit": "actual/ImportedAudit.lean.txt",
  "actual_metadata": "actual/ENDPOINTS.json",
  "provenance": "PROVENANCE.json",
  "report": "AUTHOR_REVIEW.json"
};
for(const[k,f]of Object.entries(files)){if(a[k]!==b[k]||a[k]!==read(f))throw Error("whole byte mismatch "+f);}
const r=JSON.parse(a.report);process.stdout.write(JSON.stringify({status:"PASS",checks:r.checks_passed,findings:r.findings_count,outputs:8,runs:2,native:0})+"\n");
