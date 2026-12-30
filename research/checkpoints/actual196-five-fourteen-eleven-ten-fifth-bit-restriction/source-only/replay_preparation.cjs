"use strict";
const fs=require("node:fs"),path=require("node:path"),{H}=require("./evidence_utils.cjs"),{prepare}=require("./verify_source.js");
const refs=JSON.parse(fs.readFileSync(path.join(__dirname,"INPUT_REFERENCES.json"),"utf8")),input={};
for(const[k,r]of Object.entries(refs.files)){const text=fs.readFileSync(path.join(__dirname,r.file),"utf8"),actual=H(text);for(const name of["bytes","sha256","git_blob"])if(actual[name]!==r.pin[name])throw Error("pin mismatch: "+k);input[k]=r.json?JSON.parse(text):text;}
const out=prepare(input,H);process.stdout.write(JSON.stringify(out,null,2)+"\n");process.exitCode=out.failed?1:0;
