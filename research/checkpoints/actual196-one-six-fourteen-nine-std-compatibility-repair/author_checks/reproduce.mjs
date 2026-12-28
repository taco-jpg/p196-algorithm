import { createRequire } from "node:module";
import { fileURLToPath } from "node:url";
import { dirname } from "node:path";
const require=createRequire(import.meta.url);
const {run}=require("./run_returned_runner.cjs");
const result=run(dirname(fileURLToPath(import.meta.url)));
process.stdout.write(JSON.stringify(result,null,2)+"\n");
