import fs from "node:fs";
import path from "node:path";
const dir=path.resolve(process.argv[2]||".");
const read=name=>fs.readFileSync(path.join(dir,name),"utf8");
const build=read("build_actual_matched_following.js");
const inputs=JSON.parse(read("BUILD_INPUTS.json"));
const one=new Function("INPUT",build)(inputs);
const two=new Function("INPUT",build)(JSON.parse(read("BUILD_INPUTS.json")));
const files={source:"ActualElevenOlderThirdMatchedFollowing.lean.txt",audit:"ImportedAudit.lean.txt",metadata:"ENDPOINTS.json",provenance:"PROVENANCE.json",report:"AUTHOR_REVIEW.json"};
for(const [key,file]of Object.entries(files)){
 if(one[key]!==two[key])throw Error("non-deterministic "+key);
 if(one[key]!==read(file))throw Error("complete byte mismatch "+file);
}
const r=JSON.parse(one.report);
process.stdout.write(JSON.stringify({status:"PASS",checks:r.checks_passed,findings:r.findings_count,complete_outputs:5,deterministic_executions:2,native_calls:0})+"\n");
