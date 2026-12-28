import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
import {createRequire} from "node:module";
import {spawnSync} from "node:child_process";
const dir=path.dirname(fileURLToPath(import.meta.url)),require=createRequire(import.meta.url);
const {H}=require("./hash.cjs"),{checkRetryRuntime}=require("./verify.cjs");
const E=JSON.parse(fs.readFileSync(path.join(dir,"INPUTS.json"),"utf8")),T={},cache=new Map();
for(const r of E.references){
 let text=cache.get(r.pin.git_blob);
 if(text===undefined){const local=spawnSync("git",["show",r.commit+":"+r.path],{encoding:"utf8",maxBuffer:16*1024*1024});
  if(local.status===0)text=local.stdout;else{const url="https://raw.githubusercontent.com/taco-jpg/p196-algorithm/"+r.commit+"/"+r.path;const response=await fetch(url);if(!response.ok)throw Error(response.status+" "+url);text=await response.text();}
  const p=H(text);if(p.bytes!==r.pin.bytes||p.sha256!==r.pin.sha256||p.git_blob!==r.pin.git_blob)throw Error("whole reference mismatch "+r.id);cache.set(r.pin.git_blob,text);
 }
 T[r.id]=text;
}
const result=checkRetryRuntime(T,E,H);process.stdout.write(JSON.stringify(result,null,2)+"\n");if(result.failed)process.exitCode=1;
