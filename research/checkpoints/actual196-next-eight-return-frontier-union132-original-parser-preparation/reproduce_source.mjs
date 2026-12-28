import fs from "node:fs/promises";
import path from "node:path";
import {fileURLToPath} from "node:url";
import {createRequire} from "node:module";
const here=path.dirname(fileURLToPath(import.meta.url)),req=createRequire(import.meta.url);
const {H}=req("./hash_runtime.cjs"),{checkParserSource}=req("./check_source.cjs");
const refs=JSON.parse(await fs.readFile(path.join(here,"INPUT_REFERENCES.json"),"utf8"));
const T={};
for(const r of refs){const response=await fetch("https://raw.githubusercontent.com/taco-jpg/p196-algorithm/"+r.commit+"/"+r.path);if(!response.ok)throw Error("HTTP "+response.status+" for "+r.id);T[r.id]=await response.text();}
for(const [id,f]of [["parser","native_transcript_parser.cjs"],["static","STATIC_INPUTS.json"],["delta","PROGRAM_DELTA.json"]])T[id]=await fs.readFile(path.join(here,f),"utf8");
const result=checkParserSource(T,refs,H);process.stdout.write(JSON.stringify(result,null,2)+"\n");if(result.checks_failed)process.exitCode=1;
