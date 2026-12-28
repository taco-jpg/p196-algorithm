#!/usr/bin/env node
import fs from "node:fs";import{createRequire}from"node:module";
const require=createRequire(import.meta.url),{checkPhysicalRepair}=require("./check_physical.cjs"),E=JSON.parse(fs.readFileSync(new URL("./ACTUAL_GIT_EVIDENCE.json",import.meta.url),"utf8"));const result=checkPhysicalRepair(E);process.stdout.write(JSON.stringify(result,null,2)+"\n");if(result.checks_failed)process.exitCode=1;
