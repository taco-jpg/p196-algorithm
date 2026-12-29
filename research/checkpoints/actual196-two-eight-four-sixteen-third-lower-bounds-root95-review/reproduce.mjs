import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
import {createRequire} from "node:module";
import {execFileSync} from "node:child_process";
const here=path.dirname(fileURLToPath(import.meta.url)),require=createRequire(import.meta.url);
const {H}=require("./hash_runtime.cjs"),{verify}=require("./check_source.cjs");
const R=JSON.parse(fs.readFileSync(path.join(here,"INPUT_REFERENCES.json"),"utf8"));
const M=JSON.parse(fs.readFileSync(path.join(here,"ACTUAL_METADATA.json"),"utf8"));
function get(r){const s=execFileSync("git",r.kind==="ordinary-git-blob"?["cat-file","blob",r.git_blob]:["show",r.commit+":"+r.path],{encoding:"utf8",maxBuffer:33554432});const p=H(s);if(p.bytes!==r.bytes||p.sha256!==r.sha256||p.git_blob!==r.git_blob)throw Error("Reference identity "+r.path);return s;}
const X={prefix:R.prefix,files:Object.fromEntries(Object.entries(R.files).map(([k,r])=>[k,get(r)])),refs:Object.fromEntries(Object.entries(R.refs).map(([k,r])=>[k,get(r)])),metadata:M};
const result=verify(X,H);console.log(JSON.stringify(result,null,2));if(result.failed)process.exitCode=1;
