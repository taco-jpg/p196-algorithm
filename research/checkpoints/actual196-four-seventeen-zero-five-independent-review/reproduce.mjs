import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
const here=path.dirname(fileURLToPath(import.meta.url));
const inputDirectory=process.argv[2];
if(!inputDirectory)throw Error("Usage: node reproduce.mjs <directory-of-complete-reference-texts>");
const names=["hash_runtime.js","check_review.js","INPUT_REFERENCES.json","COMBINED_REVIEW.json","CHECK_RESULTS.json","REPORT_CONTRACT_CHECKS.json","run_returned_runner.js"];
const files=Object.fromEntries(names.map(name=>[name,fs.readFileSync(path.join(here,name),"utf8")]));
const inputs=JSON.parse(files["INPUT_REFERENCES.json"]),referenceBodies={};
for(const row of inputs.references){
  if(!/^[a-z_]+$/.test(row.id))throw Error("Invalid reference identifier");
  referenceBodies[row.id]=fs.readFileSync(path.join(inputDirectory,row.id+".txt"),"utf8");
}
const module={exports:{}};
Function("module","exports",files["run_returned_runner.js"])(module,module.exports);
const result=module.exports.runReturnedTask46Review(files,referenceBodies);
process.stdout.write(JSON.stringify(result,null,2)+"\n");
