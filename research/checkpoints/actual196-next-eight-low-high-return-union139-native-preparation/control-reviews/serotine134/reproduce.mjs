import {createRequire} from "node:module";
import {fileURLToPath} from "node:url";
const require=createRequire(import.meta.url);
const {run}=require("./run_returned_runner.cjs");
process.stdout.write(JSON.stringify(run(fileURLToPath(new URL(".",import.meta.url))),null,2)+"\n");
