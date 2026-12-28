import fs from "node:fs/promises";
import path from "node:path";
import {fileURLToPath} from "node:url";
import {createRequire} from "node:module";
const here=path.dirname(fileURLToPath(import.meta.url)),require=createRequire(import.meta.url),F={};
F["REPRODUCTION_FILES.json"]=await fs.readFile(path.join(here,"REPRODUCTION_FILES.json"),"utf8");
const pins=JSON.parse(F["REPRODUCTION_FILES.json"]).files;
for(const name of Object.keys(pins)){if(name.includes("/")||name.includes("\\")||name==="."||name==="..")throw Error("Unexpected review artifact path");F[name]=await fs.readFile(path.join(here,name),"utf8");}
for(const p of JSON.parse(F["INPUTS_MANIFEST.json"]).parts){if(!/^INPUTS\.part[0-9]+\.json$/.test(p.path))throw Error("Unexpected input part");F[p.path]=await fs.readFile(path.join(here,p.path),"utf8");}
const result=require("./run_returned_runner.cjs").runReturnedReview(F);
process.stdout.write(JSON.stringify(result,null,2)+"\n");
if(result.checks_failed||result.artifact_checks_failed)process.exitCode=1;
