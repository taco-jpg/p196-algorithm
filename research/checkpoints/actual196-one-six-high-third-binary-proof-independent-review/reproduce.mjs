#!/usr/bin/env node
import fs from "node:fs";
import path from "node:path";
import {createRequire} from "node:module";
const require=createRequire(import.meta.url);
const {runReviewReproducer}=require("./run_reproduction.js");
const manifestPath=process.argv[2],inputDirectory=process.argv[3];
if(!manifestPath||!inputDirectory)throw Error("Usage: node reproduce.mjs INPUTS.json COMPLETE_INPUT_DIRECTORY");
const manifest=JSON.parse(fs.readFileSync(manifestPath,"utf8")),files={};
for(const key of Object.keys(manifest.references)){
 if(key.startsWith("/")||key.split("/").includes(".."))throw Error("Unsafe local input key");
 files[key]=fs.readFileSync(path.join(inputDirectory,key),"utf8");
}
const report=JSON.parse(fs.readFileSync(new URL("./COMBINED_REVIEW.json",import.meta.url),"utf8"));
const result=runReviewReproducer(manifest,files,report);
process.stdout.write(JSON.stringify(result,null,2)+"\n");
if(result.checks_failed)process.exitCode=1;
