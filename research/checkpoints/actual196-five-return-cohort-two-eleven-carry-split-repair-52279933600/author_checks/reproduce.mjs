#!/usr/bin/env node
// Read-only five-source measured-repair reproduction; all ordinary references are already local.
import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
import {createRequire} from "node:module";
const require=createRequire(import.meta.url);
const {H:rawH,U:bytes}=require("./hash_runtime.cjs");
const U=require("./api_helpers.cjs");
const {checkFiveCarryRepair}=require("./check_source.cjs");
if(process.argv.length!==3)throw Error("Usage: node reproduce.mjs COMPLETE_ORDINARY_REFERENCE_DIRECTORY");
const here=path.dirname(fileURLToPath(import.meta.url));
const read=p=>bytes.utf8decode(fs.readFileSync(p));
const manifest=JSON.parse(read(path.join(here,"INPUTS.json")));
const texts=Object.fromEntries(manifest.references.map(r=>[r.id,read(path.join(process.argv[2],r.id+".txt"))]));
const support=Object.fromEntries(Object.keys(manifest.support_files).map(n=>[n,read(path.join(here,n))]));
const memo=new Map(),H=t=>{if(!memo.has(t))memo.set(t,rawH(t));return memo.get(t);};
const result=checkFiveCarryRepair({manifest,texts,support},H,U);
process.stdout.write(JSON.stringify(result,null,2)+"\n");
if(result.checks_failed)process.exitCode=1;
