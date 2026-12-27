import fs from "node:fs";
import path from "node:path";
const dir=process.argv[2]||".";
const read=n=>fs.readFileSync(path.join(dir,n),"utf8");
const build=read("build_actual_corridor_fragment.js");
const input=read("BUILD_INPUTS.json");
const run=new Function("X",build);
const a=run(JSON.parse(input)),b=run(JSON.parse(input));
if(JSON.stringify(a)!==JSON.stringify(b))throw new Error("whole replay differs");
const names={"fragment":"ActualMOuterAndCorridorEntry.lean.inc","helpers":"CanonicalHelpers.lean.inc","ledger":"CALLER_LEDGER.json","bindings":"SOURCE_BINDINGS.json","report":"AUTHOR_REVIEW.json"};
for(const [key,file]of Object.entries(names)){if(a[key]!==read(file))throw new Error("output differs: "+file);}
const r=JSON.parse(a.report);process.stdout.write(JSON.stringify({status:"PASS",checks:r.checks_passed,findings:r.findings_count,native:0})+"\n");
