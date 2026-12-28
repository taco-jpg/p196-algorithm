import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
import {createRequire} from "node:module";
const require=createRequire(import.meta.url);
const {H}=require("./hash_runtime.cjs");
const {run}=require("./check_source.cjs");
const {runReturned}=require("./run_returned_runner.cjs");

export function reproduce(files) { return runReturned(files,H,run); }

if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  const here=path.dirname(fileURLToPath(import.meta.url));
  const root=path.dirname(here);
  const manifestText=fs.readFileSync(path.join(here,"INPUTS_MANIFEST.json"),"utf8");
  const manifest=JSON.parse(manifestText);
  const files={"author_checks/INPUTS_MANIFEST.json":manifestText};
  for(const part of manifest.parts)files[part.path]=fs.readFileSync(path.join(root,part.path),"utf8");
  const result=reproduce(files);
  process.stdout.write(JSON.stringify(result,null,2)+"\n");
  if(result.source_result.failed||result.preparation_failed)process.exitCode=1;
}
