"use strict";
const {H}=require("./hash_runtime.cjs");
function reconstruct(document,metadata,readText){
 const input={prefix:document.prefix,source_commit:document.source_commit,source_tree:metadata.source.tree.sha,source_preparation_tree:metadata.currentTree.sha,files:{},baseline:{},origins:{},bindingFiles:{},metadata};const memo=new Map();
 for(const r of document.references){const address=r.commit+":"+r.path;let s=memo.get(address);if(s===undefined){s=readText(r);memo.set(address,s);}const h=H(s);if(h.bytes!==r.bytes||h.sha256!==r.sha256||h.git_blob!==r.git_blob)throw Error("input mismatch "+address);if(r.group==="origins")input.origins[r.key]={content:s,origin:{commit:r.commit,path:r.path}};else input[r.group][r.key]=s;}
 const d=JSON.parse(input.files["next-eight-preparation/RUNTIME_DELTA.json"]);input.frames={controller:d.controller_frames,workflow:d.workflow_frames,cache:d.cache_adapter_frame};return input;
}
if(require.main===module){const fs=require("node:fs"),path=require("node:path"),cp=require("node:child_process");const local=n=>fs.readFileSync(path.join(__dirname,n),"utf8"),document=JSON.parse(local("INPUT_REFERENCES.json")),metadata=JSON.parse(local("ACTUAL_GIT_METADATA.json"));const input=reconstruct(document,metadata,r=>cp.execFileSync("git",["show",r.commit+":"+r.path],{encoding:"utf8",maxBuffer:16*1024*1024}));const result=require("./check_current.cjs").verify(input);const expected=JSON.parse(local("CURRENT_CHECKS.json"));if(JSON.stringify(result)!==JSON.stringify(expected))throw Error("returned result differs");process.stdout.write(JSON.stringify(result,null,2)+"\n");if(result.failed)process.exitCode=1;}
module.exports={reconstruct};
