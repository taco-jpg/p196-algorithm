import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
import {createRequire} from "node:module";
const here=path.dirname(fileURLToPath(import.meta.url));
const root=path.resolve(here,"..");
const require=createRequire(import.meta.url);
const {H}=require("./hash_runtime.cjs");
const run=require("./run_returned_runner.cjs");
const manifestText=fs.readFileSync(path.join(here,"INPUTS_MANIFEST.json"),"utf8");
const M=JSON.parse(manifestText);
const texts={};
for(const r of M.inputs){
  if(r.snapshot_path.startsWith("/")||r.snapshot_path.split("/").some(v=>v===".."||v==="."||v===""))throw Error("Unsafe snapshot path");
  texts[r.id]=fs.readFileSync(path.join(root,r.snapshot_path),"utf8");
}
const result=run(manifestText,texts,H);
process.stdout.write(JSON.stringify(result,null,2)+"\n");
if(result.checks_failed)process.exitCode=1;
