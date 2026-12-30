import fs from "node:fs";
import path from "node:path";
import assert from "node:assert/strict";
const dir=process.argv[2]||".";
const input=JSON.parse(fs.readFileSync(path.join(dir,"BUILD_INPUTS.json"),"utf8"));
const code=fs.readFileSync(path.join(dir,"build_packet.js"),"utf8");
const run=()=>new Function("input",code)(input);
const a=run(),b=run();
const files={source:"GrowingEighteenTwelveAdjacentGuards.lean.txt",audit:"ImportedAudit.lean.txt",metadata:"ENDPOINTS.json",data:"LOCAL_BALANCES.json",provenance:"PROVENANCE.json",report:"AUTHOR_REPORT.json"};
for(const [k,name]of Object.entries(files)){assert.equal(a[k],b[k],"two outputs: "+k);assert.equal(a[k],fs.readFileSync(path.join(dir,name),"utf8"),"whole file: "+name);}
const report=JSON.parse(a.report);
process.stdout.write(JSON.stringify({status:"EXACT",checks:report.checks,findings:report.findings,source_only:true,native:0})+"\n");
