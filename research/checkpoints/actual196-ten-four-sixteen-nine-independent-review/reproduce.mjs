import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
import {createRequire} from "node:module";
import {execFileSync} from "node:child_process";
const here=path.dirname(fileURLToPath(import.meta.url)),require=createRequire(import.meta.url),read=n=>fs.readFileSync(path.join(here,n),"utf8"),J=n=>JSON.parse(read(n));
const {H}=require("./hash_runtime.cjs"),{verify}=require("./check_source.cjs"),{verifyReport}=require("./check_report.cjs");
const E=J("INPUT_REFERENCES.json"),V=J("ACTUAL_METADATA.json"),T={};
for(const e of E){if(!/^[0-9a-f]{40}$/.test(e.commit)||e.path.startsWith("/")||e.path.split("/").includes(".."))throw Error("invalid immutable reference");const raw=execFileSync("git",["show",e.commit+":"+e.path],{maxBuffer:32*1024*1024}),s=raw.toString("utf8");if(!Buffer.from(s,"utf8").equals(raw))throw Error("lossy source");T[e.key]=s;}
const s=verify(T,E,V,H),r=verifyReport(J("COMBINED_REVIEW.json"),JSON.parse(T.api),s);
if(JSON.stringify(s)!==JSON.stringify(J("CHECKS.json"))||JSON.stringify(r)!==JSON.stringify(J("REPORT_CHECKS.json")))throw Error("returned result differs");
console.log(JSON.stringify({source:s.checks_passed,report:r.checks_passed,failed:s.checks_failed+r.checks_failed,native_acceptance:false},null,2));
if(s.checks_failed+r.checks_failed)process.exitCode=1;
