import fs from "node:fs";
import path from "node:path";
const root=process.argv[2]||".";
const code=fs.readFileSync(path.join(root,"build_zero_ray_seven_eight.js"),"utf8");
const input=JSON.parse(fs.readFileSync(path.join(root,"BUILD_INPUTS.json"),"utf8"));
const first=new Function("INPUT",code)(input);
const second=new Function("INPUT",code)(input);
const outputs={
  "ray_source": "ray/GrowingMatchedNineZeroRay.lean.txt",
  "ray_audit": "ray/ImportedAudit.lean.txt",
  "ray_metadata": "ray/ENDPOINTS.json",
  "generic_source": "generic/GroupThreeCutEightMatchedFollowing.lean.txt",
  "generic_audit": "generic/ImportedAudit.lean.txt",
  "generic_metadata": "generic/ENDPOINTS.json",
  "provenance": "PROVENANCE.json",
  "report": "AUTHOR_REVIEW.json"
};
for(const[k,p]of Object.entries(outputs)){
 if(first[k]!==second[k])throw Error("execution mismatch "+k);
 if(first[k]!==fs.readFileSync(path.join(root,p),"utf8"))throw Error("saved output mismatch "+p);
}
const report=JSON.parse(first.report);
process.stdout.write(JSON.stringify({status:report.status,checks:report.checks_passed,findings:report.findings_count,complete_outputs:Object.keys(outputs).length,executions:2})+"\n");
