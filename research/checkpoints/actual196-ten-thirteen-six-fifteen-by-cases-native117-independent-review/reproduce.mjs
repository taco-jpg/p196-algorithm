import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
import {createRequire} from "node:module";
const here=path.dirname(fileURLToPath(import.meta.url)),require=createRequire(import.meta.url),run=require("./run_returned_runner.cjs");
const names=["INPUTS.json","COMBINED_REVIEW.json","check_source.cjs","check_report.cjs","hash_runtime.cjs","CHECKS.json","REPORT_CHECKS.json","REPRODUCTION_FILES.json","run_returned_runner.cjs"];
const files=Object.fromEntries(names.map(n=>[n,fs.readFileSync(path.join(here,n),"utf8")]));
console.log(JSON.stringify(run(files),null,2));
