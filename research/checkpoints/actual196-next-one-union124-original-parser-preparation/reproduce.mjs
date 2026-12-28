#!/usr/bin/env node
import fs from "node:fs";
import {createRequire} from "node:module";
const require=createRequire(import.meta.url);
const {verifyNextOneNativeTranscript}=require("./native_transcript_parser.cjs");
const {buildSyntheticNextOne,refreshSyntheticTerminal}=require("./synthetic_fixtures.cjs");
const {testOneTargetParser}=require("./check_synthetic.cjs");
const {U}=require("./hash_runtime.cjs");
const staticText=new TextDecoder("utf-8",{fatal:true}).decode(fs.readFileSync(new URL("./STATIC_INPUTS.json",import.meta.url)));
const result=testOneTargetParser(verifyNextOneNativeTranscript,buildSyntheticNextOne,refreshSyntheticTerminal,staticText,U);
process.stdout.write(JSON.stringify(result,null,2)+"\n");
if(result.checks_failed)process.exitCode=1;
