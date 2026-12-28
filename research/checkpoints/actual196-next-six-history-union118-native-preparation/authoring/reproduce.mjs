#!/usr/bin/env node
/**
 * Read-only reproduction over an existing repository containing the pinned objects.
 * No network fetch, Git write, original request, receiver, Python or Lean process.
 */
import {readFileSync} from "node:fs";
import {execFileSync} from "node:child_process";
import {createHash} from "node:crypto";
import {fileURLToPath, pathToFileURL} from "node:url";
import {resolve, dirname} from "node:path";
import {checkNative118} from "./check_current.mjs";

function pinText(text){
 const bytes=Buffer.from(text,"utf8");
 return {bytes:bytes.length,sha256:createHash("sha256").update(bytes).digest("hex"),
  git_blob:createHash("sha1").update(Buffer.from("blob "+bytes.length+"\0","utf8")).update(bytes).digest("hex")};
}
function safeHex(s){if(!/^[0-9a-f]{40}$/.test(s))throw Error("Exact Git object identity required");return s;}
function safePath(s){if(typeof s!=="string"||!s||s.startsWith("/")||s.includes("\\")||s.includes("\0")||s.split("/").some(x=>!x||x==="."||x===".."))throw Error("Unsafe reference path");return s;}
function treeListing(raw){
 const rows=raw.split("\0").filter(Boolean).map(line=>{
  const m=/^([0-7]{6}) (blob) ([0-9a-f]{40}) +([0-9]+)\t(.+)$/.exec(line);
  if(!m)throw Error("Unexpected recursive Git blob metadata");
  return {path:m[5],mode:m[1],type:m[2],sha:m[3],size:Number(m[4])};
 }).sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
 return JSON.stringify(rows,null,2)+"\n";
}
function commitRecord(commit,raw){
 const headers=raw.split("\n\n",1)[0].split("\n"),tree=headers.find(x=>x.startsWith("tree "))?.slice(5);
 safeHex(tree);const parents=headers.filter(x=>x.startsWith("parent ")).map(x=>safeHex(x.slice(7)));
 return JSON.stringify({commit:safeHex(commit),tree,parents},null,2)+"\n";
}
function readReferenceBodies(manifest,gitRead){
 const bodies={};
 for(const r of manifest.references){
  if(Object.hasOwn(bodies,r.key))throw Error("Duplicate reference key");
  if(r.kind==="ordinary_blob"){
   safeHex(r.commit);safePath(r.path);
   if(/\.(?:olean|tar|gz|zip|log)$|(?:^|\/)ORIGINAL[^/]*LOG/i.test(r.path))throw Error("Opaque or log body excluded");
   bodies[r.key]=gitRead(["cat-file","blob",r.commit+":"+r.path]);
  }else if(r.kind==="git_tree_leaf_metadata"){
   bodies[r.key]=treeListing(gitRead(["ls-tree","-r","-l","-z",safeHex(r.tree)]));
  }else if(r.kind==="git_commit_metadata"){
   bodies[r.key]=commitRecord(r.commit,gitRead(["cat-file","commit",safeHex(r.commit)]));
  }else throw Error("Unsupported reference kind");
 }
 return bodies;
}
function reproduce(repository,manifestPath){
 const manifest=JSON.parse(readFileSync(manifestPath,"utf8"));
 const decoder=new TextDecoder("utf-8",{fatal:true});
 const gitRead=args=>decoder.decode(execFileSync("git",["--no-replace-objects","-C",resolve(repository),...args],{
  maxBuffer:16777216,env:{...process.env,GIT_NO_LAZY_FETCH:"1",GIT_NO_REPLACE_OBJECTS:"1",GIT_OPTIONAL_LOCKS:"0"},
  stdio:["ignore","pipe","pipe"]
 }));
 const bodies=readReferenceBodies(manifest,gitRead);
 return checkNative118(manifest,bodies,pinText);
}
export {pinText,treeListing,commitRecord,readReferenceBodies,reproduce};
if(process.argv[1]&&import.meta.url===pathToFileURL(resolve(process.argv[1])).href){
 if(process.argv.length!==3)throw Error("Usage: node reproduce.mjs /path/to/existing/repository");
 const result=reproduce(process.argv[2],resolve(dirname(fileURLToPath(import.meta.url)),"INPUT_REFERENCES.json"));
 process.stdout.write(JSON.stringify(result,null,2)+"\n");
}
