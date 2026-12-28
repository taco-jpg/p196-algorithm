#!/usr/bin/env node
import {readFileSync} from "node:fs";
import {execFileSync} from "node:child_process";
import {fileURLToPath} from "node:url";
import path from "node:path";
const here=path.dirname(fileURLToPath(import.meta.url));
const read=name=>readFileSync(path.join(here,name),"utf8");
const manifest=JSON.parse(read("AUTHOR_INPUTS.json"));
let files;
if(process.argv[2]==="--texts-json"){
  files=JSON.parse(readFileSync(path.resolve(process.argv[3]),"utf8"));
}else{
  const repo=path.resolve(process.argv[2]||process.cwd());files={};
  for(const r of manifest.references){
    if(!/^[0-9a-f]{40}$/.test(r.commit)||!r.path.startsWith("research/checkpoints/")||
       r.path.includes("..")||r.path.includes("\0")||/\.(?:olean|tar|gz|zip)$/.test(r.path))
      throw Error("Disallowed ordinary reference "+r.role);
    if(r.role==="saved_diagnostic"&&(r.commit!=="d61004de00c358f2784a651ebb09210908436537"||
       r.path!=="research/checkpoints/serotine95-native119-original-52209428152/ORIGINAL_JOB.log"))
      throw Error("Only the exact already-saved ordinary diagnostic is allowed");
    files[r.role]=execFileSync("git",["-C",repo,"show",r.commit+":"+r.path],{encoding:"utf8",maxBuffer:16*1024*1024});
  }
}
const m={exports:{}};Function("module",read("run_returned_runner.js"))(m);
const result=m.exports.runReturned(read("check_source.js"),read("hash_runtime.js"),{manifest,files});
process.stdout.write(JSON.stringify(result,null,2)+"\n");
if(result.checks_failed)process.exitCode=1;
