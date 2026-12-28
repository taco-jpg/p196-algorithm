#!/usr/bin/env node
import fs from "node:fs";
import {createRequire} from "node:module";
import {execFileSync} from "node:child_process";
const require=createRequire(import.meta.url);
const {H}=require("./hash_runtime.cjs");
const {checkRoot}=require("./check_root.cjs");
const manifest=JSON.parse(fs.readFileSync(new URL("./INPUT_MANIFEST.json",import.meta.url),"utf8"));
const texts={};
for(const [id,o] of Object.entries(manifest.ordinary_inputs)) texts[id]=execFileSync("git",["show",o.commit+":"+o.path],{encoding:"utf8",maxBuffer:8*1024*1024});
const meta=execFileSync("git",["show","--no-patch","--format=%H%n%T%n%P",manifest.source_commit],{encoding:"utf8"}).trim().split("\n");
const actual={sha:meta[0],tree:{sha:meta[1]},parents:meta[2].split(" ").filter(Boolean).map(sha=>({sha}))};
const result=checkRoot(manifest,texts,actual,H);
process.stdout.write(JSON.stringify(result,null,2)+"\n");
if(result.checks_failed)process.exitCode=1;
