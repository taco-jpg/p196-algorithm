import fs from "node:fs";
import {createRequire} from "node:module";
const require=createRequire(import.meta.url),dir=new URL(".",import.meta.url);
const manifest=JSON.parse(fs.readFileSync(new URL("ARTIFACT_PINS.json",dir),"utf8"));
const files=Object.fromEntries(manifest.artifacts.map(r=>[r.file,fs.readFileSync(new URL(r.file,dir),"utf8")]));
const {runReturned}=require("./run_returned_runner.cjs");
console.log(JSON.stringify(runReturned(files,manifest),null,2));
