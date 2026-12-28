import {readFileSync} from "node:fs";
import {execFileSync} from "node:child_process";
import {checkReceiver} from "./check_current.mjs";
import {H} from "./hash_runtime.mjs";
const I=JSON.parse(readFileSync(new URL("./INPUTS.json",import.meta.url),"utf8")),maps={current:{},external:{}};
for(const r of I.references){const s=execFileSync("git",["show",r.commit+":"+r.path],{encoding:"utf8",maxBuffer:4*1024*1024}),h=H(s);if(["bytes","sha256","git_blob"].some(k=>h[k]!==r[k]))throw Error("Input pin "+r.key);maps[r.set][r.key]=s;}
const result=checkReceiver(maps.current,maps.external,H);process.stdout.write(JSON.stringify(result,null,2)+"\n");if(result.checks_failed)process.exitCode=1;
