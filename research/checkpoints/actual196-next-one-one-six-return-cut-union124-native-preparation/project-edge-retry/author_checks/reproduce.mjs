#!/usr/bin/env node
import fs from "node:fs";
import {createRequire} from "node:module";
const require=createRequire(import.meta.url);
const {checkProjectEdgeRepair}=require("./check_source.cjs");
const {H}=require("./hash_runtime.cjs");
const decode=path=>new TextDecoder("utf-8",{fatal:true}).decode(fs.readFileSync(path));
const manifest=JSON.parse(decode(new URL("./INPUTS.json",import.meta.url)));
const root=new URL("../../../../../",import.meta.url),files={};
for(const item of manifest.files)files[item.path]=decode(new URL(item.path,root));
const result=checkProjectEdgeRepair(manifest,files,H);
process.stdout.write(JSON.stringify(result,null,2)+"\n");
if(result.checks_failed)process.exitCode=1;
