import fs from "node:fs";
import {createRequire} from "node:module";
const require=createRequire(import.meta.url);
const {H}=require("./hash_runtime.cjs");
const {check}=require("./check.cjs");
const input=JSON.parse(fs.readFileSync(new URL("./INPUTS.json",import.meta.url),"utf8"));
const result=check(input,H);process.stdout.write(JSON.stringify(result,null,2)+"\n");
if(result.checks_failed)process.exitCode=1;
