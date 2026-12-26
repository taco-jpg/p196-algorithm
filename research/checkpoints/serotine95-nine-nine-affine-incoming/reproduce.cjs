const fs=require("fs");
const vm=require("vm");
const p=__dirname+"/";
vm.runInThisContext(fs.readFileSync(p+"evidence_utilities.js","utf8"));
vm.runInThisContext(fs.readFileSync(p+"verify_source.js","utf8"));
const result=authorCheckNineNine(JSON.parse(fs.readFileSync(p+"VERIFIER_INPUTS.json","utf8")),makeEvidenceUtilities());
process.stdout.write(JSON.stringify(result,null,2)+"\n");
if(result.checks_failed)process.exitCode=1;
