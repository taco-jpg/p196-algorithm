import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
import {createRequire} from "node:module";
const require=createRequire(import.meta.url),{runReturned}=require("./run_returned_runner.js"),here=path.dirname(fileURLToPath(import.meta.url));
if(process.argv.length!==3)throw Error("Usage: node reproduce.mjs ORDINARY_REFERENCE_DIRECTORY");
const root=path.resolve(process.argv[2]),manifest=JSON.parse(fs.readFileSync(path.join(here,"INPUTS.json"),"utf8")),expected=JSON.parse(fs.readFileSync(path.join(here,"CHECKS.json"),"utf8"));
const files=Object.fromEntries(Object.keys(manifest.references).map(k=>[k,fs.readFileSync(path.join(root,k),"utf8")]));
process.stdout.write(JSON.stringify(runReturned(files,manifest,expected),null,2)+"\n");
