#!/usr/bin/env node
import {readFileSync} from "node:fs";
import {execFileSync} from "node:child_process";
import {createHash} from "node:crypto";
import {dirname,resolve} from "node:path";
import {fileURLToPath,pathToFileURL} from "node:url";
import {checkTask19Inputs} from "./check_review.mjs";
import {checkTask19Report} from "./check_report.mjs";
function hashText(text){
 const b=Buffer.from(text,"utf8");
 return{bytes:b.length,sha256:createHash("sha256").update(b).digest("hex"),
  git_blob:createHash("sha1").update(Buffer.from("blob "+b.length+"\0")).update(b).digest("hex")};
}
function reproduce(repository,here){
 const manifest=JSON.parse(readFileSync(resolve(here,"INPUT_REFERENCES.json"),"utf8")),I={files:{}};
 const decoder=new TextDecoder("utf-8",{fatal:true});
 for(const r of manifest.references){
  if(!/^[0-9a-f]{40}$/.test(r.commit)||r.repository!=="taco-jpg/p196-algorithm"||r.path.startsWith("/")||r.path.includes("\\")||r.path.split("/").some(p=>!p||p==="."||p===".."))throw Error("Unsafe immutable source reference");
  if(/\.(?:olean|zip|gz|tar|log)$|(?:^|\/)ORIGINAL[^/]*LOG/i.test(r.path))throw Error("Opaque/log input excluded");
  const content=decoder.decode(execFileSync("git",["--no-replace-objects","-C",resolve(repository),"cat-file","blob",r.commit+":"+r.path],{
   maxBuffer:1048576,stdio:["ignore","pipe","pipe"],env:{...process.env,GIT_NO_LAZY_FETCH:"1",GIT_NO_REPLACE_OBJECTS:"1",GIT_OPTIONAL_LOCKS:"0"}
  }));
  I.files[r.key]={content,origin:{commit:r.commit,path:r.path},pin:r.pin};
 }
 const current=checkTask19Inputs(I,hashText),report=JSON.parse(readFileSync(resolve(here,"COMBINED_REVIEW.json"),"utf8")),contract=checkTask19Report(report,current,I);
 const expected=JSON.parse(readFileSync(resolve(here,"CHECKS.json"),"utf8")),expectedContract=JSON.parse(readFileSync(resolve(here,"REPORT_CONTRACT_CHECKS.json"),"utf8"));
 if(JSON.stringify(current)!==JSON.stringify(expected)||JSON.stringify(contract)!==JSON.stringify(expectedContract))throw Error("Saved result differs from returned checker");
 return{schema:"p196-task19-returned-review-summary-v1",reviewed_commit:report.reviewed_commit,genuine_source_checks:current.passed,report_contract_checks:contract.passed,failed:0,complete_input_count:manifest.complete_input_count,complete_input_bytes:manifest.complete_input_bytes,native_processes:0,original_requests:0,opaque_body_reads:0,ref_mutations:0};
}
export {hashText,reproduce};
if(process.argv[1]&&import.meta.url===pathToFileURL(resolve(process.argv[1])).href){
 if(process.argv.length!==3)throw Error("Usage: node reproduce.mjs /path/to/existing/repository");
 process.stdout.write(JSON.stringify(reproduce(process.argv[2],dirname(fileURLToPath(import.meta.url))),null,2)+"\n");
}
