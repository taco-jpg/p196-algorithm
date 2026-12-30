"use strict";
const fs=require("fs"),path=require("path");
const dir=process.argv[2];
if(!dir)throw Error("Usage: node run_review.cjs EXACT_INPUT_DIRECTORY");
const refs=require("./INPUT_REFS.json").refs;
const H=require(path.resolve(dir,refs.find(x=>x.key==="hash").file)).H;
const raw={};
for(const r of refs){const s=fs.readFileSync(path.resolve(dir,r.file),"utf8"),h=H(s);if(h.bytes!==r.pin.bytes||h.sha256!==r.pin.sha256||h.git_blob!==r.pin.git_blob)throw Error("Input identity mismatch: "+r.key);raw[r.key]=s;}
const input={source:raw.source,audit:raw.audit,api:JSON.parse(raw.api),deps:JSON.parse(raw.deps),prep:JSON.parse(raw.prep),finite:JSON.parse(raw.finite),known:[...JSON.parse(raw.original_catalogue).accepted_provider_closure,...JSON.parse(raw.original_outer).accepted_provider_closure]};
const result=require("./verify.cjs")(input,H,require("./inverse.cjs"));
process.stdout.write(JSON.stringify(result,null,2)+"\n");
if(result.checks_failed)process.exitCode=1;
