import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
import {createRequire} from "node:module";
const root=path.dirname(fileURLToPath(import.meta.url));
const require=createRequire(import.meta.url);
const {runReturned}=require("./run_returned_runner.cjs");
const result=runReturned(p=>fs.readFileSync(path.join(root,p),"utf8"));
process.stdout.write(JSON.stringify(result,null,2)+"\n");
