import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
import runner from "./run_returned_runner.cjs";
const here=path.dirname(fileURLToPath(import.meta.url));
const files=Object.fromEntries(fs.readdirSync(here).filter(n=>/\.(json|cjs)$/.test(n)).map(n=>[n,fs.readFileSync(path.join(here,n),"utf8")]));
console.log(JSON.stringify(runner.reproduce(files),null,2));
