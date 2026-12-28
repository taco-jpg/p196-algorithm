import {readFile} from "node:fs/promises";
import {createRequire} from "node:module";
const require=createRequire(import.meta.url);
const {hashText}=require("./hash_runtime.cjs");
const {verifyPayload}=require("./run_returned_runner.cjs");
const manifest=JSON.parse(await readFile(new URL("./INPUTS_MANIFEST.json",import.meta.url),"utf8"));
let complete="";
for(const p of manifest.parts){
 const text=await readFile(new URL("./"+p.file,import.meta.url),"utf8");
 const pin=hashText(text);
 if(!["bytes","sha256","git_blob"].every(k=>pin[k]===p[k]))throw Error("Input part pin mismatch: "+p.file);
 const part=JSON.parse(text);
 if(part.index!==p.index)throw Error("Input part index mismatch");
 complete+=part.chunk;
}
const pin=hashText(complete);
if(!["bytes","sha256","git_blob"].every(k=>pin[k]===manifest.complete_input[k]))throw Error("Complete input pin mismatch");
const result=verifyPayload(JSON.parse(complete));
process.stdout.write(JSON.stringify(result,null,2)+"\n");
if(result.checks_failed)process.exitCode=1;
