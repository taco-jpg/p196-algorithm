import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
const root=path.dirname(fileURLToPath(import.meta.url));
const read=n=>fs.readFileSync(path.join(root,n),"utf8");
const U=new Function("return "+read("evidence_utils.js"))();
const manifest=JSON.parse(read("AUTHOR_INPUTS_MANIFEST.json"));
let full="";
for(const part of manifest.ordered_parts){const t=read(part.path),pin=U.pin(t);for(const key of ["bytes","sha256","git_blob_sha1"])if(pin[key]!==part[key])throw new Error("Input part mismatch: "+part.path);full+=t;}
if(JSON.stringify(U.pin(full))!==JSON.stringify(manifest.concatenation))throw new Error("Full input mismatch");
const check=new Function("return ("+read("check_source.js")+")")();
const result=check(JSON.parse(full),U),expected=JSON.parse(read("AUTHOR_CHECKS.json"));
if(JSON.stringify(result)!==JSON.stringify(expected))throw new Error("Exact static result differs");
console.log(JSON.stringify({checks_passed:result.checks_passed,checks_failed:result.checks_failed,exact_reproduction:true}));
if(result.checks_failed)process.exitCode=1;
