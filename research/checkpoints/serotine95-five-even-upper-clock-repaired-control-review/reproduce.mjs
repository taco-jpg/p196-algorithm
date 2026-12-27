import fs from "node:fs";
import path from "node:path";
import {execFileSync} from "node:child_process";
import {fileURLToPath} from "node:url";
const here=path.dirname(fileURLToPath(import.meta.url));
const readLocal=n=>fs.readFileSync(path.join(here,n),"utf8");
const run=new Function(readLocal("reconstruct_inputs.js")+";return reproduceRootRepairedFiveReview;")();
const result=run(readLocal,r=>execFileSync("git",["show",r.commit+":"+r.path],{encoding:"utf8",maxBuffer:64*1024*1024}));
process.stdout.write(JSON.stringify(result,null,2)+"\n");
