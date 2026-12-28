import {readFileSync} from "node:fs";
import {execFileSync} from "node:child_process";
import {checkControl} from "./check_control.mjs";
import {H} from "./hash_runtime.mjs";
const input=JSON.parse(readFileSync(new URL("./INPUTS.json",import.meta.url),"utf8"));
const maps={current:{},baseline:{}};
for(const r of input.references){const body=execFileSync("git",["show",r.commit+":"+r.path],{encoding:"utf8",maxBuffer:32*1024*1024});const h=H(body);if(["bytes","sha256","git_blob"].some(k=>h[k]!==r[k]))throw Error("Whole input mismatch: "+r.key);maps[r.set][r.key]=body;}
const result=checkControl(maps.current,maps.baseline,input.metadata,H);
process.stdout.write(JSON.stringify(result,null,2)+"\n");
if(result.checks_failed)process.exitCode=1;
