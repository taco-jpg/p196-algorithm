import fs from "node:fs";
import {createRequire} from "node:module";
const require=createRequire(import.meta.url);
const {H}=require("./hash_runtime.cjs");
const run=require("./run_returned_runner.cjs");
const read=name=>fs.readFileSync(new URL(name,import.meta.url),"utf8");
const manifest=JSON.parse(read("INPUTS_MANIFEST.json"));
let text="";
for(const part of manifest.parts){
 const raw=read(part.file);
 if(JSON.stringify(H(raw))!==JSON.stringify(part.pin))throw Error("Input part hash: "+part.file);
 const body=JSON.parse(raw);
 if(body.index!==part.index||JSON.stringify(H(body.text))!==JSON.stringify(part.text_pin))throw Error("Input part body: "+part.file);
 text+=body.text;
}
if(JSON.stringify(H(text))!==JSON.stringify(manifest.input_pin))throw Error("Complete input hash");
const result=run(JSON.parse(text));
process.stdout.write(JSON.stringify(result,null,2)+"\n");
if(result.checks_failed)process.exitCode=1;
