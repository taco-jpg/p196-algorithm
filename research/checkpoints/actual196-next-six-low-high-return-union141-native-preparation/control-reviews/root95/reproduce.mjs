import fs from "node:fs";
import {fileURLToPath} from "node:url";
import path from "node:path";
import {createRequire} from "node:module";
import {execFileSync} from "node:child_process";
const here=path.dirname(fileURLToPath(import.meta.url)), require=createRequire(import.meta.url);
const {H}=require("./hash_runtime.cjs"),{verify}=require("./check_current_source.cjs");
const R=JSON.parse(fs.readFileSync(path.join(here,"INPUT_REFERENCES.json"),"utf8"));
const M=JSON.parse(fs.readFileSync(path.join(here,"ACTUAL_METADATA.json"),"utf8"));
function get(r){const s=execFileSync("git",["show",r.commit+":"+r.path],{encoding:"utf8",maxBuffer:33554432});const p=H(s);if(p.bytes!==r.bytes||p.sha256!==r.sha256||p.git_blob!==r.git_blob)throw Error("reference identity "+r.path);return s;}
const Z={prefix:R.prefix,files:Object.fromEntries(Object.entries(R.files).map(([k,r])=>[k,get(r)])),binding:get(R.binding),contract:get(R.contract),baseline:Object.fromEntries(Object.entries(R.baseline).map(([k,r])=>[k,get(r)])),source:M.source,binding_meta:M.binding_meta,tree:M.tree};
const x=verify(Z,H);const historical=[];
for(const old of M.baseline_tree.tree.filter(q=>q.type==="blob"&&q.path.endsWith(".py")&&!["prepare_next_history_gate.py","git_origin_cache.py","source_review_contract.py"].includes(q.path))){const current=M.current_top_tree.tree.find(q=>q.path===old.path);historical.push({name:old.path,pass:!!current&&current.sha===old.sha&&current.size===old.size});}
const failed=x.failed+historical.filter(q=>!q.pass).length;
console.log(JSON.stringify({source_checks:x.passed,historical_literal_programs:historical.length,passed:x.passed+historical.filter(q=>q.pass).length,failed,qualification:x.qualification},null,2));
if(failed)process.exitCode=1;
