import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
import {createRequire} from "node:module";
import {execFileSync} from "node:child_process";
const dir=path.dirname(fileURLToPath(import.meta.url)),repo=path.resolve(process.argv[2]||process.cwd()),require=createRequire(import.meta.url);
const names=["INPUT_REFERENCES.json","GIT_SOURCE_EVIDENCE.json","PHYSICAL_SOURCE_EVIDENCE.json","hash_runtime.cjs","check_current.cjs","check_physical.cjs","check_report.cjs","CONTROL_REVIEW.json","CONTROL_CHECKS.json","PHYSICAL_CHECKS.json","REPORT_CHECKS.json"];
const files=Object.fromEntries(names.map(n=>[n,fs.readFileSync(path.join(dir,n),"utf8")]));
const refs=JSON.parse(files["INPUT_REFERENCES.json"]).references,contents={};
for(const r of refs){if(!/^[0-9a-f]{40}$/.test(r.ref)||r.path.startsWith("/")||r.path.split("/").includes(".."))throw Error("Invalid immutable source locator");contents[r.key]=execFileSync("git",["-C",repo,"show",r.ref+":"+r.path],{encoding:"utf8",maxBuffer:16777216});}
const result=require("./run_returned_runner.cjs")(files,contents);
process.stdout.write(JSON.stringify(result,null,2)+"\n");
if(result.checks_failed)process.exitCode=1;
