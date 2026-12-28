#!/usr/bin/env node
import fs from "node:fs";
import {createRequire} from "node:module";
const require=createRequire(import.meta.url),{H}=require("./hash_runtime.cjs"),{checkTask42ParserSource}=require("./check_source.cjs");
const names=["native_transcript_parser.cjs","STATIC_INPUTS.json","PARSER_ADAPTATION.json","PARSER_CONTRACT.json","ACTUAL_INPUT_TEMPLATE.json","INPUT_REFERENCES.json","run_parser.mjs","hash_runtime.cjs","README.md"];
const files=Object.fromEntries(names.map(n=>[n,fs.readFileSync(new URL("./"+n,import.meta.url),"utf8")]));
const refs=JSON.parse(files["INPUT_REFERENCES.json"]).references,texts={};
await Promise.all(refs.map(async r=>{const response=await fetch("https://raw.githubusercontent.com/taco-jpg/p196-algorithm/"+r.commit+"/"+r.path);if(!response.ok)throw Error("Reference "+r.id+" HTTP"+response.status);texts[r.id]=await response.text();}));
const result=checkTask42ParserSource(files,texts,H);
process.stdout.write(JSON.stringify(result,null,2)+"\n");
if(result.checks_failed)process.exitCode=1;
