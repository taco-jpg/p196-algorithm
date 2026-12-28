#!/usr/bin/env node
import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
import {createRequire} from "node:module";
const require=createRequire(import.meta.url);
const here=path.dirname(fileURLToPath(import.meta.url));
const result=require("./run_returned_runner.cjs")(name=>fs.readFileSync(path.join(here,name),"utf8"));
console.log(JSON.stringify(result,null,2));
if(result.checks_failed!==0)process.exitCode=1;
