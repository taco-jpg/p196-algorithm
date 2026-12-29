"use strict";
const fs=require("fs"),cp=require("child_process"),path=require("path");
const dir=__dirname,{H}=require("./hash_runtime.cjs"),{verify}=require("./check_current.cjs");
const manifest=JSON.parse(fs.readFileSync(path.join(dir,"INPUT_REFERENCES.json"),"utf8"));
const I={files:{},refs:{},metadata:JSON.parse(fs.readFileSync(path.join(dir,"ACTUAL_METADATA.json"),"utf8"))};
for(const r of manifest.references){const text=cp.execFileSync("git",["show",r.origin.commit+":"+r.origin.path],{encoding:"utf8",maxBuffer:16*1024*1024});const p=H(text);if(p.bytes!==r.pin.bytes||p.sha256!==r.pin.sha256||p.git_blob!==r.pin.git_blob)throw Error("input pin "+r.id);if(r.kind==="file")I.files[r.id]=text;else I.refs[r.id]={text,origin:r.origin,pin:r.pin,actual_sha:r.actual_sha};}
const sm={exports:{}};new Function("module","exports",I.files["construction/serialization.cjs"])(sm,sm.exports);
const result=verify(I,H,sm.exports);process.stdout.write(JSON.stringify(result,null,2)+"\n");if(result.failed)process.exitCode=1;
