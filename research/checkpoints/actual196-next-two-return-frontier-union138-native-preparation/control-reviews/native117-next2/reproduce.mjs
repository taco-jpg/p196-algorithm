import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
import {createRequire} from "node:module";
const root=path.dirname(fileURLToPath(import.meta.url));
const require=createRequire(import.meta.url);
const run=require("./run_returned_runner.cjs");
const read=name=>fs.readFileSync(path.join(root,name),"utf8");
process.stdout.write(JSON.stringify(run(read),null,2)+"\n");
