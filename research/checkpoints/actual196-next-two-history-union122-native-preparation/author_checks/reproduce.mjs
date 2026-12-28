#!/usr/bin/env node
import fs from "node:fs";
import path from "node:path";
import { createRequire } from "node:module";
const require=createRequire(import.meta.url);
const {runNative122Reproducer}=require("./run_reproduction.js");
const manifestPath=process.argv[2],inputDirectory=process.argv[3];
if(!manifestPath||!inputDirectory)throw new Error("Usage: node reproduce.mjs INPUTS.json COMPLETE_INPUT_DIRECTORY");
const manifest=JSON.parse(fs.readFileSync(manifestPath,"utf8")),files={};
for(const key of Object.keys(manifest.references)){
 if(key.startsWith("/")||key.split("/").includes(".."))throw new Error("Unsafe local input key");
 files[key]=fs.readFileSync(path.join(inputDirectory,key),"utf8");
}
const result=runNative122Reproducer(manifest,files);
process.stdout.write(JSON.stringify(result,null,2)+"\n");
if(result.checks_failed)process.exitCode=1;
