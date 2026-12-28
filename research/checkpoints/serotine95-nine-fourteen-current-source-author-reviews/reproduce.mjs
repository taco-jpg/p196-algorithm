import fs from "node:fs";
import {createRequire} from "node:module";
const require=createRequire(import.meta.url);
const {H}=require("./hash_runtime.cjs");
const {checkNineFourteen}=require("./check.cjs");
const r=checkNineFourteen(JSON.parse(fs.readFileSync(new URL("./INPUTS.json",import.meta.url),"utf8")),H);
process.stdout.write(JSON.stringify(r,null,2)+"\n");if(r.checks_failed)process.exitCode=1;
