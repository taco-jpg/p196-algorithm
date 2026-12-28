#!/usr/bin/env node
import {readFileSync} from "node:fs";
import {execFileSync} from "node:child_process";
import {fileURLToPath} from "node:url";
import path from "node:path";
const here=path.dirname(fileURLToPath(import.meta.url));
const repo=path.resolve(process.argv[2]||process.cwd());
const read=name=>readFileSync(path.join(here,name),"utf8");
const manifest=JSON.parse(read("INPUTS.json")),files={};
for(const [role,r]of Object.entries(manifest.references)){
  if(!/^[0-9a-f]{40}$/.test(r.commit)||r.path.includes("..")||r.path.startsWith("/")||
     /\.(?:olean|tar|gz|zip)$|ORIGINAL_(?:JOB_)?LOG\.txt|ORIGINAL_RECEIVER_LOG\.txt/i.test(r.path))
    throw Error("Disallowed reference "+role);
  files[role]=execFileSync("git",["-C",repo,"show",r.commit+":"+r.path],
    {encoding:"utf8",maxBuffer:16*1024*1024});
}
const adapter=Function("module",read("run_returned_runner.js")+"\n;return module.exports;")({exports:{}});
const result=adapter.runReturned(read("check_current.js"),read("hash_runtime.js"),{manifest,files});
process.stdout.write(JSON.stringify(result,null,2)+"\n");
if(result.checks_failed)process.exitCode=1;
