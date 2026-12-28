import {readFileSync} from "node:fs";
import {createRequire} from "node:module";
import {fileURLToPath} from "node:url";
const require=createRequire(import.meta.url);
const {runReturned}=require("./run_returned_runner.cjs");
export function reproduce(readText=(name)=>readFileSync(new URL(name,import.meta.url),"utf8")) {
  return runReturned(readText);
}
if(process.argv[1] && fileURLToPath(import.meta.url)===process.argv[1]) {
  const result=reproduce();
  process.stdout.write(JSON.stringify(result,null,2)+"\n");
  if(result.failed)process.exitCode=1;
}
