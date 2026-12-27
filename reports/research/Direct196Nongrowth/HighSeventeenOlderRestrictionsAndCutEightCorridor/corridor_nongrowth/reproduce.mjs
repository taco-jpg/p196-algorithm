import fs from "node:fs";
import path from "node:path";
const root=process.argv[2]||".";
const code=fs.readFileSync(path.join(root,"build_derived_outer.js"),"utf8");
const input=JSON.parse(fs.readFileSync(path.join(root,"BUILD_INPUTS.json"),"utf8"));
const a=new Function("INPUT",code)(input),b=new Function("INPUT",code)(input);
const outputs={
  "source": "GroupThreeSmallFollowingNineCorridor.lean.txt",
  "audit": "ImportedAudit.lean.txt",
  "metadata": "ENDPOINTS.json",
  "provenance": "PROVENANCE.json",
  "report": "AUTHOR_REVIEW.json"
};
for(const[k,p]of Object.entries(outputs)){if(a[k]!==b[k]||a[k]!==fs.readFileSync(path.join(root,p),"utf8"))throw Error("Mismatch "+p);}
const report=JSON.parse(a.report);process.stdout.write(JSON.stringify({status:report.status,checks:report.checks_passed,findings:report.findings_count,outputs:5,runs:2})+"\n");
