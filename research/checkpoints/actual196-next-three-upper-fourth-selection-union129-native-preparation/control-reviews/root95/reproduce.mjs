import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { createRequire } from "node:module";
import { execFileSync } from "node:child_process";
const here=path.dirname(fileURLToPath(import.meta.url)),require=createRequire(import.meta.url);
const {H}=require("./hash-runtime.cjs"),{verify}=require("./verify-current-control.cjs"),{verifyReport}=require("./verify-report.cjs");
const read=n=>fs.readFileSync(path.join(here,n),"utf8"),J=n=>JSON.parse(read(n));
const E=J("INPUT_REFERENCES.json"),V=J("ACTUAL_METADATA.json"),T={};
for(const e of E){
 if(!/^[0-9a-f]{40}$/.test(e.commit)||typeof e.path!=="string"||e.path.startsWith("/")||e.path.split("/").includes(".."))throw Error("invalid immutable source reference");
 const raw=execFileSync("git",["show",e.commit+":"+e.path],{maxBuffer:32*1024*1024});
 const text=raw.toString("utf8");
 if(!Buffer.from(text,"utf8").equals(raw))throw Error("source is not lossless UTF-8:"+e.key);
 T[e.key]=text;
}
const s=verify(T,E,V,H),c=verifyReport(J("CONTROL_REVIEW.json"),JSON.parse(T["bound:CONTROL_REVIEW_CONTRACT.json"]),JSON.parse(T["bound:binding/ACTUAL_SOURCE_BINDING.json"]),s);
if(JSON.stringify(s)!==JSON.stringify(J("SOURCE_CHECKS.json")))throw Error("source check replay differs");
if(JSON.stringify(c)!==JSON.stringify(J("REPORT_CHECKS.json")))throw Error("report check replay differs");
console.log(JSON.stringify({source:s.status,source_checks:s.checks_passed,report:c.status,report_checks:c.checks_passed,failed:s.checks_failed+c.checks_failed,native_acceptance:false},null,2));
if(s.checks_failed+c.checks_failed)process.exitCode=1;
