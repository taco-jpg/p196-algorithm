#!/usr/bin/env node
// Read-only source binding reproduction. Every reference must already be local.
import fs from "node:fs";
import path from "node:path";
import {createRequire} from "node:module";
const require=createRequire(import.meta.url);
const {checkParserBindings}=require("./check_bindings.cjs");
const {H}=require("./hash_runtime.cjs");
if(process.argv.length!==3)throw Error("Usage: node reproduce_bindings.mjs COMPLETE_ORDINARY_REFERENCE_DIRECTORY");
const decode=p=>new TextDecoder("utf-8",{fatal:true}).decode(fs.readFileSync(p));
const names=["INPUT_REFERENCES.json","PARSER_ADAPTATION.json","STATIC_INPUTS.json","PARSER_CONTRACT.json","ACTUAL_INPUT_TEMPLATE.json","native_transcript_parser.cjs","synthetic_fixtures.cjs","hash_runtime.cjs","run_parser.mjs","reproduce.mjs","run_returned_runner.cjs"];
const files=Object.fromEntries(names.map(name=>[name,decode(new URL("./"+name,import.meta.url))]));
const manifest=JSON.parse(files["INPUT_REFERENCES.json"]);
const refs=Object.fromEntries(manifest.references.map(r=>[r.id,decode(path.join(process.argv[2],r.id+".txt"))]));
const result=checkParserBindings(files,refs,H);
process.stdout.write(JSON.stringify(result,null,2)+"\n");
if(result.checks_failed)process.exitCode=1;
