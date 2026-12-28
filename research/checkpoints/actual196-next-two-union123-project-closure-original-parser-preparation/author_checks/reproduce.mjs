#!/usr/bin/env node
// Reads an already populated ordinary-reference directory; runs synthetic fixtures only.
import fs from "node:fs";
import path from "node:path";
import {createRequire} from "node:module";
const require=createRequire(import.meta.url);
const {reproduceParserPreparation}=require("./run_returned_checks.cjs");
const root=process.argv[2];
if(!root)throw Error("Usage: node reproduce.mjs COMPLETE_ORDINARY_REFERENCE_DIRECTORY");
const decode=p=>new TextDecoder("utf-8",{fatal:true}).decode(fs.readFileSync(p));
const manifest=JSON.parse(decode(new URL("./INPUTS.json",import.meta.url)));
const files=Object.fromEntries(Object.keys(manifest.references).map(key=>{
  if(key.split("/").some(v=>!v||v==="."||v==="..")||key.includes("\\"))throw Error("Unsafe reference key");
  return[key,decode(path.join(root,key))];
}));
const result=reproduceParserPreparation(files,manifest,
  decode(new URL("./check_parser.cjs",import.meta.url)),
  decode(new URL("./CHECKS.json",import.meta.url)));
process.stdout.write(JSON.stringify(result,null,2)+"\n");
if(result.checks_failed)process.exitCode=1;
