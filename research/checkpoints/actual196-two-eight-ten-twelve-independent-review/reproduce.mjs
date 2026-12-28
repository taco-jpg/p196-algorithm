import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
const base=path.dirname(fileURLToPath(import.meta.url));
const inputDir=process.argv[2];
if(!inputDir)throw Error("Usage: node reproduce.mjs <directory-of-complete-reference-texts>");
const read=n=>fs.readFileSync(path.join(base,n),"utf8");
const inputs=JSON.parse(read("INPUT_REFERENCES.json"));
const texts=Object.fromEntries(inputs.references.map(r=>[r.id,fs.readFileSync(path.join(inputDir,r.id+".txt"),"utf8")]));
const {reproduceTask47}=Function("const module={exports:{}};"+read("run_returned_runner.js")+";return module.exports;")();
const result=reproduceTask47({texts,inputs,checkerSource:read("check_review.js"),hashSource:read("hash_runtime.js"),
  report:JSON.parse(read("COMBINED_REVIEW.json")),expectedResult:JSON.parse(read("CHECK_RESULTS.json")),
  expectedContract:JSON.parse(read("REPORT_CONTRACT_CHECKS.json"))});
process.stdout.write(JSON.stringify(result,null,2)+"\n");
