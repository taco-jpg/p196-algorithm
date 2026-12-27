import {readFileSync} from "node:fs";
import {execFileSync} from "node:child_process";
import {dirname,join} from "node:path";
import {fileURLToPath} from "node:url";
const here=dirname(fileURLToPath(import.meta.url));
const readReview=p=>readFileSync(join(here,p),"utf8");
const getInput=p=>execFileSync("git",["show",p.commit+":"+p.path],{encoding:"utf8",maxBuffer:8*1024*1024});
const run=Function(readReview("reproduce_core.js")+";return reproduceFiveReview;")();
process.stdout.write(JSON.stringify(run(readReview,getInput))+"\n");
