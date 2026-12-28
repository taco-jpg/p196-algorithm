#!/usr/bin/env node
import fs from "node:fs";
import path from "node:path";
import {createRequire} from "node:module";
const require=createRequire(import.meta.url);
const {runReceiverReproduction}=require("./run_reproduction.js");
const [manifestPath,inputDirectory]=process.argv.slice(2);
if(!manifestPath||!inputDirectory)throw Error("Usage: node reproduce.mjs INPUTS.json COMPLETE_INPUT_DIRECTORY");
const manifest=JSON.parse(fs.readFileSync(manifestPath,"utf8")),files={};
for(const key of Object.keys(manifest.references)){
 if(path.isAbsolute(key)||key.includes("\\")||key.split("/").some(x=>!x||x==="."||x===".."))throw Error("Unsafe reference key");
 files[key]=fs.readFileSync(path.join(inputDirectory,...key.split("/")),"utf8");
}
const result=runReceiverReproduction(manifest,files);
process.stdout.write(JSON.stringify(result,null,2)+"\n");
if(result.checks_failed)process.exitCode=1;
