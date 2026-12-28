#!/usr/bin/env node
import fs from "node:fs";
import {createRequire} from "node:module";
import {execFileSync} from "node:child_process";
const require=createRequire(import.meta.url);
const {H}=require("./hash_runtime.cjs");
const {admitCustody}=require("./admit_custody.cjs");
const read=n=>fs.readFileSync(new URL("./"+n,import.meta.url),"utf8");
const git=args=>execFileSync("git",args,{encoding:"utf8",maxBuffer:8*1024*1024});
const manifest=JSON.parse(read("CUSTODY_INPUT_ORIGINS.json")),input={};
for(const [key,o] of Object.entries(manifest.ordinary_inputs)){
 const raw=git(["show",o.commit+":"+o.path]),pin=H(raw);
 if(pin.bytes!==o.bytes||pin.sha256!==o.sha256||pin.git_blob!==o.git_blob)throw Error("Immutable input mismatch: "+key);
 input[key]=JSON.parse(raw);
}
input.terminal=JSON.parse(read(manifest.terminal_file));
input.commits={};
for(const key of ["data","descriptor","batch"]){
 const lines=git(["show","--no-patch","--format=%H%n%T%n%P",manifest.publication_commits[key]]).trim().split("\n");
 input.commits[key]={sha:lines[0],tree:{sha:lines[1]},parents:lines[2].split(" ").filter(Boolean).map(sha=>({sha}))};
}
input.memberLeaves=[];
for(const [role,o] of Object.entries(input.descriptor.carrier.members)){
 const line=git(["ls-tree","-l","--full-tree",input.descriptor.carrier.tree,"--",o.path]).trimEnd();
 const m=/^([0-7]{6}) (\w+) ([0-9a-f]{40}) +(\d+)\t(.+)$/.exec(line);
 if(!m||m[1]!=="100644"||m[2]!=="blob")throw Error("Invalid member metadata: "+role);
 input.memberLeaves.push({role,path:m[5],bytes:Number(m[4]),git_blob:m[3],sha256:o.sha256});
}
input.publicationDeltas={};
const edges={data:["activation","data"],descriptor:["data","descriptor"],batch:["descriptor","batch"]};
for(const [key,[before,after]]of Object.entries(edges)){
 const raw=git(["diff-tree","--no-commit-id","--raw","-r","--no-abbrev",manifest.publication_commits[before],manifest.publication_commits[after]]);
 input.publicationDeltas[key]=raw.trim().split("\n").filter(Boolean).map(line=>{
  const m=/^:([0-7]{6}) ([0-7]{6}) ([0-9a-f]{40}) ([0-9a-f]{40}) ([A-Z])\t(.+)$/.exec(line);
  if(!m)throw Error("Unexpected Git delta");
  return{path:m[6],before:m[5]==="A"?null:{sha:m[3]},after:{sha:m[4],mode:m[2]}};
 });
}
input.output_prefix=manifest.output_prefix;
input.output_subtree=manifest.output_subtree;
const result=admitCustody(input,H);
process.stdout.write(JSON.stringify(result,null,2)+"\n");
if(result.checks_failed)process.exitCode=1;
