import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
import {createRequire} from "node:module";
const require=createRequire(import.meta.url);
const {runReturned}=require("./run_returned_runner.cjs");
export function reproduce(){
  const directory=path.dirname(fileURLToPath(import.meta.url));
  const names=["INPUTS.json","check_source.cjs","hash_runtime.cjs","RUNNER_INPUT_PINS.json","CHECKS.json"];
  return runReturned(Object.fromEntries(names.map(n=>[n,fs.readFileSync(path.join(directory,n),"utf8")])));
}
if(process.argv[1]&&path.resolve(process.argv[1])===fileURLToPath(import.meta.url)){
  process.stdout.write(JSON.stringify(reproduce(),null,2)+"\n");
}
