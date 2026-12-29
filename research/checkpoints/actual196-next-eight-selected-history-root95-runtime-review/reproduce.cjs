"use strict";
const fs=require("fs"),cp=require("child_process"),path=require("path");
const {H}=require("./hash_runtime.cjs"),{check}=require("./check_current.cjs");
const dir=__dirname,refs=JSON.parse(fs.readFileSync(path.join(dir,"INPUT_REFERENCE.json"),"utf8")),input=JSON.parse(fs.readFileSync(path.join(dir,"ACTUAL_GIT_EVIDENCE.json"),"utf8"));
input.files={};for(const[k,p]of Object.entries(refs.origins)){const body=cp.execFileSync("git",["show",p.commit+":"+p.path],{maxBuffer:16*1024*1024}).toString("utf8"),h=H(body);if(h.bytes!==p.bytes||h.sha256!==p.sha256||h.git_blob!==p.git_blob)throw Error("input pin "+k);input.files[k]=body;}
const out=check(input,H);process.stdout.write(JSON.stringify(out,null,2)+"\n");if(out.checks_failed)process.exitCode=1;
