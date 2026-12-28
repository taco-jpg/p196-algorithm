#!/usr/bin/env node
import fs from "node:fs";
import {createRequire} from "node:module";
const require=createRequire(import.meta.url);
const {H}=require("./hash_runtime.cjs");
const {checkSource}=require("./check_source.cjs");
const input=JSON.parse(fs.readFileSync(new URL("./INPUTS.json",import.meta.url),"utf8"));
const expected=JSON.parse(fs.readFileSync(new URL("./CHECKS.json",import.meta.url),"utf8"));
const actual=checkSource(input,H);
if(JSON.stringify(actual)!==JSON.stringify(expected))throw Error("Returned source-check reproduction differs");
process.stdout.write(JSON.stringify({passed:actual.passed,failed:actual.failed,native_acceptance:false})+"\n");
if(actual.failed)process.exitCode=1;
