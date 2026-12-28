#!/usr/bin/env node
import {readFileSync} from "node:fs";
import {execFileSync} from "node:child_process";
import {createHash} from "node:crypto";
import {dirname,resolve} from "node:path";
import {fileURLToPath,pathToFileURL} from "node:url";
import {checkZeroBranchRepair} from "./check_source.mjs";
function hashText(text){
 const b=Buffer.from(text,"utf8");
 return {bytes:b.length,sha256:createHash("sha256").update(b).digest("hex"),
  git_blob:createHash("sha1").update(Buffer.from("blob "+b.length+"\0")).update(b).digest("hex")};
}
function reproduce(repository,here){
 const manifest=JSON.parse(readFileSync(resolve(here,"INPUT_REFERENCES.json"),"utf8")),I={files:{}};
 const saved=manifest.authorized_saved_diagnostic;
 const decoder=new TextDecoder("utf-8",{fatal:true});
 for(const r of manifest.references){
  if(r.repository!=="taco-jpg/p196-algorithm"||!/^[0-9a-f]{40}$/.test(r.commit)||r.path.startsWith("/")||r.path.includes("\\")||r.path.split("/").some(p=>!p||p==="."||p===".."))throw Error("Unsafe immutable text reference");
  if(/\.(?:olean|zip|gz|tar)$/i.test(r.path))throw Error("Opaque input excluded");
  if(/(?:^|\/)ORIGINAL[^/]*LOG/i.test(r.path)&&!(r.key==="saved_log"&&r.commit===saved.commit&&r.path===saved.path&&JSON.stringify(r.pin)===JSON.stringify(saved.pin)))throw Error("Unapproved saved diagnostic");
  const content=decoder.decode(execFileSync("git",["--no-replace-objects","-C",resolve(repository),"cat-file","blob",r.commit+":"+r.path],{
   maxBuffer:1048576,stdio:["ignore","pipe","pipe"],env:{...process.env,GIT_NO_LAZY_FETCH:"1",GIT_NO_REPLACE_OBJECTS:"1",GIT_OPTIONAL_LOCKS:"0"}
  }));
  I.files[r.key]={content,origin:{commit:r.commit,path:r.path},pin:r.pin};
 }
 const api=JSON.parse(readFileSync(resolve(here,"API_BINDINGS.json"),"utf8"));
 const current=checkZeroBranchRepair(I,api,hashText),expected=JSON.parse(readFileSync(resolve(here,"AUTHOR_CHECKS.json"),"utf8"));
 if(current.failed||JSON.stringify(current)!==JSON.stringify(expected))throw Error("Returned checker differs from saved passing result");
 return {schema:"p196-zero-branch-repair-reproduction-v1",source_commit:api.reviewed_commit,
  author_checks:current.passed,failed:0,complete_input_count:manifest.complete_input_count,complete_input_bytes:manifest.complete_input_bytes,
  native_processes:0,accepted_proof_replays:0,original_endpoint_requests:0,artifact_requests:0,ref_mutations:0,
  qualification:"The authorized immutable saved diagnostic is read as ordinary text. The formal original parser is not invoked."};
}
export {hashText,reproduce};
if(process.argv[1]&&import.meta.url===pathToFileURL(resolve(process.argv[1])).href){
 if(process.argv.length!==3)throw Error("Usage: node reproduce.mjs /path/to/existing/repository");
 process.stdout.write(JSON.stringify(reproduce(process.argv[2],dirname(fileURLToPath(import.meta.url))),null,2)+"\n");
}
