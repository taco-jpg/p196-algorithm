import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
const dir=path.dirname(fileURLToPath(import.meta.url));
const read=n=>fs.readFileSync(path.join(dir,n),"utf8");
const U=Function("return "+read("evidence_utils.js"))();
const m=JSON.parse(read("AUTHOR_INPUTS_MANIFEST.json"));
let text="";
for(const p of m.parts){const t=read(p.path),pin=U.pin(t);if(pin.bytes!==p.bytes||pin.sha256!==p.sha256||pin.git_blob_sha1!==p.git_blob_sha1)throw Error("part mismatch "+p.path);text+=t;}
if(JSON.stringify(U.pin(text))!==JSON.stringify(m.whole))throw Error("whole input mismatch");
const base=Function("return "+read("check_historical_source.js"))();
const check=Function("return "+read("check_source.js"))();
const result=check(JSON.parse(text),U,base);
if(JSON.stringify(result)!==JSON.stringify(JSON.parse(read("AUTHOR_CHECKS.json"))))throw Error("result mismatch");
if(result.checks_failed)throw Error("source checks failed");
process.stdout.write(JSON.stringify({status:"PASS",historical_source_checks:result.historical_source_checks,current_split_checks:result.current_split_checks,checks_passed:result.checks_passed,checks_failed:result.checks_failed,native_execution:false,scalar_census:false})+"\n");
