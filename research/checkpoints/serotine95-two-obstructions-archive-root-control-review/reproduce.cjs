const fs=require("fs"),vm=require("vm"),p=__dirname+"/";
for(const name of ["evidence_utilities.js","python_regions.js","review_controls.js"])vm.runInThisContext(fs.readFileSync(p+name,"utf8"));
const r=reviewTwoObstructionArchive(JSON.parse(fs.readFileSync(p+"REVIEW_INPUTS.json","utf8")),makeEvidenceUtilities(),defsGitBlob,pythonRegions);
process.stdout.write(JSON.stringify(r,null,2)+"\n");
if(r.checks_failed)process.exitCode=1;
