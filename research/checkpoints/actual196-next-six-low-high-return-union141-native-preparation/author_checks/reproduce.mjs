import fs from "node:fs/promises";
import path from "node:path";
import {fileURLToPath} from "node:url";
import {createRequire} from "node:module";
const here=path.dirname(fileURLToPath(import.meta.url));
const require=createRequire(import.meta.url);
export async function reproduce(){
 const manifest=JSON.parse(await fs.readFile(path.join(here,"INPUTS_MANIFEST.json"),"utf8"));
 const inputs=Object.fromEntries(await Promise.all(manifest.inputs.map(async e=>[e.id,await fs.readFile(path.join(here,e.file),"utf8")])));
 const artifacts=Object.fromEntries(await Promise.all(["hash_runtime.cjs","check_source.cjs","check_binding.cjs"].map(async n=>[n,await fs.readFile(path.join(here,n),"utf8")])));
 return require("./run_returned_runner.cjs").run(manifest,inputs,artifacts);
}
if(process.argv[1]===fileURLToPath(import.meta.url))process.stdout.write(JSON.stringify(await reproduce(),null,2)+"\n");
