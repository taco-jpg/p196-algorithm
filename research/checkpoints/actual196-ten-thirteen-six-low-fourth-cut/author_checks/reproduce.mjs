import fs from "node:fs";
import {createRequire} from "node:module";
const require=createRequire(import.meta.url);
const {H}=require("./hash_runtime.cjs"),{checkLowFourth}=require("./check_source.cjs");
const I=JSON.parse(fs.readFileSync(new URL("INPUTS.json",import.meta.url),"utf8"));
const checks=checkLowFourth(I,H),failed=checks.filter(x=>!x.pass);
process.stdout.write(JSON.stringify({passed:checks.length-failed.length,failed})+"\n");
if(failed.length)process.exitCode=1;
