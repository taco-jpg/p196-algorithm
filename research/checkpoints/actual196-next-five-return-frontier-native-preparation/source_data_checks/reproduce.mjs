#!/usr/bin/env node
import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
import {createRequire} from "node:module";
const require=createRequire(import.meta.url);
const {H:rawH,U:bytes}=require("./hash_runtime.cjs");
const {extractNative119}=require("./api_helpers.cjs");
const {checkFiveSourceData}=require("./check_source_data.cjs");
if(process.argv.length!==4)throw Error("Usage: node reproduce.mjs COMPLETE_REFERENCE_DIRECTORY CANDIDATE_PREPARATION_DIRECTORY");
const here=path.dirname(fileURLToPath(import.meta.url));
const read=p=>bytes.utf8decode(fs.readFileSync(p));
const memo=new Map(),H=t=>{if(!memo.has(t))memo.set(t,rawH(t));return memo.get(t);};
const manifest=JSON.parse(read(path.join(here,"INPUTS.json")));
const references=Object.fromEntries(manifest.references.map(r=>[r.id,read(path.join(process.argv[2],r.id+".txt"))]));
for(const r of manifest.references){const p=H(references[r.id]);if(p.bytes!==r.bytes||p.sha256!==r.sha256||p.git_blob!==r.git_blob)throw Error("Reference pin "+r.id);}
const files=Object.fromEntries(Object.keys(manifest.local_files).map(n=>[n,read(path.join(process.argv[3],n))]));
for(const[n,p]of Object.entries(manifest.local_files)){const q=H(files[n]);if(JSON.stringify(q)!==JSON.stringify(p))throw Error("Current file pin "+n);}
const prefix=JSON.parse(files["TARGET_AUTHORITY_BINDINGS.json"]).targets[0].source_path.split("/sources/")[0];
const result=checkFiveSourceData(files,JSON.parse(references.r001),JSON.parse(references.r002),references.r003,H,extractNative119,prefix);
process.stdout.write(JSON.stringify(result,null,2)+"\n");
if(result.checks_failed)process.exitCode=1;
