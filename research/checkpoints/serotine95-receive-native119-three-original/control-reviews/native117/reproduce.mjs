#!/usr/bin/env node
import {readFileSync} from "node:fs";
import {execFileSync} from "node:child_process";
import {createHash} from "node:crypto";
import {dirname,resolve} from "node:path";
import {fileURLToPath,pathToFileURL} from "node:url";
import {checkNative119ThreeReceiver} from "./check_control.mjs";
import {checkNative119ThreeControlReport} from "./check_report.mjs";
function hashText(text){
 const b=Buffer.from(text,"utf8");
 return {bytes:b.length,sha256:createHash("sha256").update(b).digest("hex"),git_blob:createHash("sha1").update(Buffer.from("blob "+b.length+"\0")).update(b).digest("hex")};
}
export function reproduceFromInput(I,H,report,saved,savedContract){
 const current=checkNative119ThreeReceiver(I,H),contract=checkNative119ThreeControlReport(report,current,I,H);
 if(current.failed||contract.failed||JSON.stringify(current)!==JSON.stringify(saved)||JSON.stringify(contract)!==JSON.stringify(savedContract))throw Error("Returned independent checks differ");
 return {schema:"p196-native119-three-native117-reproduced-control-v1",source_commit:report.source_commit,independent_checks:current.passed,report_contract_checks:contract.passed,failed:0,complete_input_count:Object.keys(I.files).length,complete_input_bytes:Object.values(I.files).reduce((n,r)=>n+H(r.content).bytes,0),original_requests:0,original_log_body_reads:0,opaque_body_reads:0,native_processes:0,ref_mutations:0};
}
function reproduce(repository,here){
 const repo=resolve(repository),env={...process.env,GIT_NO_LAZY_FETCH:"1",GIT_NO_REPLACE_OBJECTS:"1",GIT_OPTIONAL_LOCKS:"0"};
 const decoder=new TextDecoder("utf-8",{fatal:true});
 const git=args=>decoder.decode(execFileSync("git",["--no-replace-objects","-C",repo,...args],{maxBuffer:2097152,stdio:["ignore","pipe","pipe"],env}));
 const manifest=JSON.parse(readFileSync(resolve(here,"INPUT_REFERENCES.json"),"utf8")),I={files:{}};
 for(const r of manifest.references){
  if(r.repository!=="taco-jpg/p196-algorithm"||!/^[0-9a-f]{40}$/.test(r.commit)||r.path.startsWith("/")||r.path.includes("\\")||r.path.split("/").some(p=>!p||p==="."||p===".."))throw Error("Unsafe immutable input");
  if(/(?:\.olean|\.zip|\.tar|\.gz)$|ORIGINAL[^/]*LOG/i.test(r.path))throw Error("Original/opaque body excluded");
  const content=git(["cat-file","blob",r.commit+":"+r.path]);
  I.files[r.key]={content,origin:{commit:r.commit,path:r.path},pin:r.pin};
 }
 const expectedMetadata=JSON.parse(readFileSync(resolve(here,"GIT_METADATA.json"),"utf8")),commits=[],diffs=[];
 for(const expected of expectedMetadata.commits){
  if(!/^[0-9a-f]{40}$/.test(expected.commit))throw Error("Unsafe metadata commit");
  const raw=git(["cat-file","-p",expected.commit]),headers=raw.split("\n\n")[0];
  const tree=/^tree ([0-9a-f]{40})$/m.exec(headers)?.[1],parents=[...headers.matchAll(/^parent ([0-9a-f]{40})$/gm)].map(x=>x[1]);
  if(!tree||parents.length!==1)throw Error("Unexpected commit metadata");
  commits.push({commit:expected.commit,tree,parents});
  const parts=git(["diff-tree","--no-commit-id","--raw","--no-abbrev","-r","-z",parents[0],expected.commit]).split("\0");
  if(parts.at(-1)==="")parts.pop();
  if(parts.length%2)throw Error("Unexpected exact diff framing");
  const files=[];
  for(let i=0;i<parts.length;i+=2){
   const m=/^:[0-7]{6} [0-7]{6} [0-9a-f]{40} ([0-9a-f]{40}) ([AM])$/.exec(parts[i]);
   if(!m)throw Error("Unexpected diff change kind");
   files.push({path:parts[i+1],status:m[2]==="A"?"added":"modified",git_blob:m[1]});
  }
  files.sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
  diffs.push({commit:expected.commit,files});
 }
 const w=expectedMetadata.workflow_listing;
 const names=git(["ls-tree","--name-only",w.commit+":"+w.path]).trimEnd().split("\n").sort();
 I.metadata={schema:expectedMetadata.schema,commits,diffs,workflow_listing:{commit:w.commit,path:w.path,names}};
 if(JSON.stringify(I.metadata)!==JSON.stringify(expectedMetadata))throw Error("Actual immutable Git metadata differs");
 const report=JSON.parse(readFileSync(resolve(here,"CONTROL_REVIEW.json"),"utf8"));
 const saved=JSON.parse(readFileSync(resolve(here,"CHECKS.json"),"utf8")),savedContract=JSON.parse(readFileSync(resolve(here,"REPORT_CONTRACT_CHECKS.json"),"utf8"));
 return reproduceFromInput(I,hashText,report,saved,savedContract);
}
export {hashText,reproduce};
if(process.argv[1]&&import.meta.url===pathToFileURL(resolve(process.argv[1])).href){
 if(process.argv.length!==3)throw Error("Usage: node reproduce.mjs /path/to/existing/repository");
 process.stdout.write(JSON.stringify(reproduce(process.argv[2],dirname(fileURLToPath(import.meta.url))),null,2)+"\n");
}
