import { readFileSync } from "node:fs";
import { createRequire } from "node:module";
const require = createRequire(import.meta.url);
const {run}=require("./run_returned_runner.cjs");
const read=name=>readFileSync(new URL(name,import.meta.url),"utf8");
console.log(JSON.stringify(run(read)));
