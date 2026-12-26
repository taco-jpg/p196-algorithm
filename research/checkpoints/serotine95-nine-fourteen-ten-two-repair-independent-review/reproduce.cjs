const fs=require("fs"),vm=require("vm"),p=__dirname+"/";
vm.runInThisContext(fs.readFileSync(p+"evidence_utilities.js","utf8"));
vm.runInThisContext(fs.readFileSync(p+"verify_repair.js","utf8"));
const r=reviewNineFourteenRepair(JSON.parse(fs.readFileSync(p+"REVIEW_INPUTS.json","utf8")),makeEvidenceUtilities(),defsGitBlob);
process.stdout.write(JSON.stringify(r,null,2)+"\n");
if(r.checks_failed)process.exitCode=1;
