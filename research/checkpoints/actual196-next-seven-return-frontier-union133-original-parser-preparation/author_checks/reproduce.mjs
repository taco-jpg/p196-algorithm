import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { createRequire } from "node:module";
const here=path.dirname(fileURLToPath(import.meta.url));
const require=createRequire(import.meta.url);
const {H}=require("./hash_runtime.cjs");
const {check}=require("./check_source.cjs");
const read=name=>fs.readFileSync(path.join(here,name),"utf8");
const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const manifest=JSON.parse(read("INPUTS_MANIFEST.json"));
let text="";
for(const part of manifest.parts){const content=read(part.file);if(!equal(H(content),part.pin))throw Error("Input part pin: "+part.file);text+=content;}
if(!equal(H(text),manifest.complete_input))throw Error("Complete assembled input pin");
const input=JSON.parse(text);
const reproduction=JSON.parse(read("REPRODUCTION_FILES.json"));
for(const [name,pin]of Object.entries(reproduction)){if(!equal(H(read(name)),pin))throw Error("Reproduction source pin: "+name);}
const result=check(input,H);
const expected=JSON.parse(read("CHECKS.json"));
if(!equal(result,expected)||result.checks_failed!==0)throw Error("Current source checks do not reproduce");
console.log(JSON.stringify({status:"CURRENT_PARSER_SOURCE_CHECKS_REPRODUCED",checks_passed:result.checks_passed,checks_failed:result.checks_failed,complete_ordinary_references:Object.keys(input.files).length,parser_function_evaluations:0,actual_parser_invocations:0,synthetic_parser_invocations:0,original_requests:0,archive_requests:0,native_invocations:0}));
