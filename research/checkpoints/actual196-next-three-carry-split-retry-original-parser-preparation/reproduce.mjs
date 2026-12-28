#!/usr/bin/env node
// Exact source rebinding only. No synthetic or actual transcript parser is called.
import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
import {createRequire} from "node:module";
const require=createRequire(import.meta.url);
const {H:rawH,U:bytes}=require("./hash_runtime.cjs");
const {checkParserRebinding}=require("./check_rebinding.cjs");
if(process.argv.length!==3)throw Error("Usage: node reproduce.mjs COMPLETE_ORDINARY_REFERENCE_DIRECTORY");
const here=path.dirname(fileURLToPath(import.meta.url));
const read=p=>bytes.utf8decode(fs.readFileSync(p));
const names=["INPUT_REFERENCES.json","PARSER_ADAPTATION.json","STATIC_INPUTS.json","PARSER_CONTRACT.json","ACTUAL_INPUT_TEMPLATE.json","native_transcript_parser.cjs","hash_runtime.cjs","run_parser.mjs"];
const files=Object.fromEntries(names.map(n=>[n,read(path.join(here,n))]));
const manifest=JSON.parse(files["INPUT_REFERENCES.json"]);
const refs=Object.fromEntries(manifest.references.map(r=>[r.id,read(path.join(process.argv[2],r.id+".txt"))]));
const memo=new Map(),H=t=>{if(!memo.has(t))memo.set(t,rawH(t));return memo.get(t);};
const result=checkParserRebinding(files,refs,H);
process.stdout.write(JSON.stringify(result,null,2)+"\n");
if(result.checks_failed)process.exitCode=1;
