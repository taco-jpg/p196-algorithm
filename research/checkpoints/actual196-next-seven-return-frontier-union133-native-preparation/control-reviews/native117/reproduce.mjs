import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { createRequire } from "node:module";
const here=path.dirname(fileURLToPath(import.meta.url));
const require=createRequire(import.meta.url);
const {H}=require("./hash_runtime.cjs");
const checkControl=require("./check_control.cjs");
const checkReport=require("./check_report.cjs");
const read=name=>fs.readFileSync(path.join(here,name),"utf8");
const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const manifest=JSON.parse(read("INPUTS_MANIFEST.json"));
let text="";
for(const part of manifest.parts){const content=read(part.file);if(!equal(H(content),part.pin))throw Error("Input part pin: "+part.file);text+=content;}
if(!equal(H(text),manifest.complete_input))throw Error("Complete assembled input pin");
const input=JSON.parse(text);
const reproduction=JSON.parse(read("REPRODUCTION_FILES.json"));
for(const [name,pin]of Object.entries(reproduction)){if(!equal(H(read(name)),pin))throw Error("Reproduction source pin: "+name);}
const sourceResult=checkControl(input,H);
if(!equal(sourceResult,JSON.parse(read("CHECKS.json")))||sourceResult.checks_failed!==0)throw Error("Current source checks do not reproduce");
const contract=JSON.parse(input.bodies[input.references[input.maps.extra.bound_contract].body_id]);
const reportResult=checkReport(JSON.parse(read("CONTROL_REVIEW.json")),contract,input,H);
if(!equal(reportResult,JSON.parse(read("REPORT_CHECKS.json")))||reportResult.checks_failed!==0)throw Error("Current report checks do not reproduce");
console.log(JSON.stringify({status:"CURRENT_CONTROL_SOURCE_AND_REPORT_REPRODUCED",source_checks_passed:sourceResult.checks_passed,report_checks_passed:reportResult.checks_passed,checks_passed:sourceResult.checks_passed+reportResult.checks_passed,checks_failed:0,complete_ordinary_references:Object.keys(input.references).length,unique_complete_bodies:Object.keys(input.bodies).length,candidate_python_executions:0,actual_parser_invocations:0,synthetic_parser_invocations:0,original_requests:0,archive_requests:0,opaque_body_reads:0,native_invocations:0}));
