import fs from "node:fs";
import path from "node:path";
import vm from "node:vm";
import {fileURLToPath} from "node:url";
const base=path.dirname(fileURLToPath(import.meta.url));
const read=n=>fs.readFileSync(path.join(base,n),"utf8");
const H=vm.runInNewContext(read("evidence_utilities.js"));
const manifest=JSON.parse(read("INPUTS_MANIFEST.json"));
const pieces=manifest.parts.map(p=>{const s=read(p.path);if(JSON.stringify(H.pin(s))!==JSON.stringify({bytes:p.bytes,sha256:p.sha256,git_blob_sha1:p.git_blob_sha1}))throw Error("part pin");return s;});
const inputText=pieces.join("");
if(JSON.stringify(H.pin(inputText))!==JSON.stringify(manifest.whole))throw Error("whole input pin");
const review=vm.runInNewContext("("+read("check_source.js")+")");
const result=review(JSON.parse(inputText),H);
if(JSON.stringify(result)!==JSON.stringify(JSON.parse(read("EXECUTED_CHECKS.json"))))throw Error("result mismatch");
console.log(JSON.stringify({checks_passed:result.checks_passed,checks_failed:result.checks_failed}));
if(result.checks_failed)process.exitCode=1;

