import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
import {createRequire} from "node:module";
import {execFileSync} from "node:child_process";
const here=path.dirname(fileURLToPath(import.meta.url)),require=createRequire(import.meta.url);
const {H}=require("./hash_runtime.cjs"),{verify}=require("./check_source.cjs");
const O=JSON.parse(fs.readFileSync(path.join(here,"INPUT_ORIGIN.json"),"utf8")),M=JSON.parse(fs.readFileSync(path.join(here,"ACTUAL_METADATA.json"),"utf8"));
let all="",pos=0;
for(const p of O.parts){const raw=execFileSync("git",["show",O.commit+":"+O.prefix+"/"+p.path],{encoding:"utf8",maxBuffer:4194304});const h=H(raw);if(h.git_blob!==p.git_blob||h.sha256!==p.sha256||h.bytes!==p.bytes)throw Error("part identity");const part=JSON.parse(raw);if(part.start_utf16!==pos)throw Error("part boundary");all+=part.chunk;pos+=part.chunk.length;}
const h=H(all);if(h.git_blob!==O.assembled_input.git_blob||h.sha256!==O.assembled_input.sha256||h.bytes!==O.assembled_input.bytes)throw Error("assembled identity");
const input=JSON.parse(all),refs=Object.fromEntries(input.refs.map(r=>[r.id,r]));
const Z={refs,source:refs["current/sources/NineTwelveFourThirteenIncomingCover.lean.txt"].text,audit:refs["current/sources/ImportedAudit.lean.txt"].text,api:refs["binding/API_BINDINGS.json"].text,binding:refs["binding/ACTUAL_SOURCE_BINDING.json"].text,...M};
const result=verify(Z,H);console.log(JSON.stringify({passed:result.passed,failed:result.failed,qualification:result.qualification},null,2));if(result.failed)process.exitCode=1;
