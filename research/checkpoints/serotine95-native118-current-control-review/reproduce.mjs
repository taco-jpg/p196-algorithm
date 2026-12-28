import {readFileSync} from "node:fs";
import {execFileSync} from "node:child_process";
import {createHash} from "node:crypto";
import {fileURLToPath} from "node:url";
import {dirname,resolve} from "node:path";
import {check} from "./check_current.mjs";
const here=dirname(fileURLToPath(import.meta.url)),I=JSON.parse(readFileSync(resolve(here,"INPUTS.json"),"utf8")),T={};
const H=text=>{const b=Buffer.from(text,"utf8");return {bytes:b.length,sha256:createHash("sha256").update(b).digest("hex"),git_blob:createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length+"\0"),b])).digest("hex")};};
for(const [key,r] of Object.entries(I.references)){const text=execFileSync("git",["show",r.commit+":"+r.path],{encoding:"utf8",maxBuffer:16*1024*1024}),p=H(text);if(p.bytes!==r.bytes||p.sha256!==r.sha256||p.git_blob!==r.git_blob)throw Error("Whole reference mismatch: "+key);T[key]=text;}
const result=check(T,I,H),expected=JSON.parse(readFileSync(resolve(here,"CHECKS.json"),"utf8"));
if(JSON.stringify(result)!==JSON.stringify(expected))throw Error("Returned check result differs");
process.stdout.write(JSON.stringify(result,null,2)+"\n");
if(result.checks_failed)process.exitCode=1;
