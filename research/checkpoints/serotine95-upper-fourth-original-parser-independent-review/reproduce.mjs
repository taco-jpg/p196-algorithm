import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
import {createRequire} from "node:module";
import {execFileSync} from "node:child_process";
const here=path.dirname(fileURLToPath(import.meta.url)),require=createRequire(import.meta.url),read=n=>fs.readFileSync(path.join(here,n),"utf8"),J=n=>JSON.parse(read(n));
const {H}=require("./hash-runtime.cjs"),{verify}=require("./verify-source.cjs"),E=J("INPUT_REFERENCES.json"),V=J("ACTUAL_METADATA.json"),T={};
for(const e of E){if(!/^[0-9a-f]{40}$/.test(e.commit)||e.path.startsWith("/")||e.path.split("/").includes(".."))throw Error("invalid reference");const raw=execFileSync("git",["show",e.commit+":"+e.path],{maxBuffer:32*1024*1024}),s=raw.toString("utf8");if(!Buffer.from(s,"utf8").equals(raw))throw Error("lossy source");T[e.key]=s;}
const result=verify(T,E,V,H);if(JSON.stringify(result)!==JSON.stringify(J("CHECKS.json")))throw Error("returned check output differs");console.log(JSON.stringify({status:result.status,passed:result.checks_passed,failed:result.checks_failed,parser_evaluations:0,native_acceptance:false},null,2));if(result.checks_failed)process.exitCode=1;
