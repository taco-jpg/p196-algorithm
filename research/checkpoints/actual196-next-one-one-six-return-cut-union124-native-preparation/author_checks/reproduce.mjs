#!/usr/bin/env node
import fs from "node:fs";
import {createRequire} from "node:module";
const require=createRequire(import.meta.url);
const {H}=require("./hash_runtime.cjs");
const {checkOneTarget}=require("./check_source.cjs");
const root=new URL("../",import.meta.url);
const read=x=>new TextDecoder("utf-8",{fatal:true}).decode(fs.readFileSync(new URL(x,root)));
const manifest=JSON.parse(read("author_checks/INPUTS.json"));
const pinned=p=>{const text=read(p.path),hash=H(text);for(const k of["bytes","sha256","git_blob"])if(hash[k]!==p[k])throw Error("Input pin "+p.path+" "+k);return text;};
const files=Object.fromEntries(manifest.files.map(p=>[p.name,pinned(p)]));
const input={prefix:manifest.prefix,files,baseline:pinned(manifest.baseline),frames:JSON.parse(pinned(manifest.frames)).frames,cache_listing:JSON.parse(pinned(manifest.cache_listing)),descriptor:JSON.parse(pinned(manifest.descriptor)),descriptor_origin:manifest.descriptor_origin,stage_pin:manifest.stage_pin};
const result=checkOneTarget(input,H);
process.stdout.write(JSON.stringify(result,null,2)+"\n");
if(result.checks_failed)process.exitCode=1;
