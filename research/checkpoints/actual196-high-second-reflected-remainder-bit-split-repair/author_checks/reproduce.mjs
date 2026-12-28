import fs from "node:fs";
import {createRequire} from "node:module";
const require=createRequire(import.meta.url);
const {check}=require("./check_source.cjs");
const read=n=>JSON.parse(fs.readFileSync(new URL(n,import.meta.url),"utf8"));
const actual=check(read("INPUTS.json"));
if(JSON.stringify(actual)!==JSON.stringify(read("CHECKS.json"))||actual.checks_failed)throw new Error("Returned author checks differ");
console.log(JSON.stringify({checks_passed:actual.checks_passed,checks_failed:actual.checks_failed,native_acceptance:false}));
