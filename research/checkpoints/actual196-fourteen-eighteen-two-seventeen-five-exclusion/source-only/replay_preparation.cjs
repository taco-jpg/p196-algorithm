"use strict";
const fs=require("node:fs"),path=require("node:path"),{H}=require("./evidence_utils.cjs"),{prepare}=require("./verify_source.js");
const base=__dirname,refs=JSON.parse(fs.readFileSync(path.join(base,"INPUT_REFERENCES.json"),"utf8")),input={};
function read(r){const text=fs.readFileSync(path.join(base,r.file),"utf8"),pin=H(text);for(const k of["bytes","sha256","git_blob"])if(pin[k]!==r.pin[k])throw Error("pin mismatch: "+r.file);return r.json?JSON.parse(text):text;}
for(const[k,r]of Object.entries(refs.files))input[k]=read(r);
input.suppliers=refs.suppliers.map(r=>({key:r.key,module:r.module,body:read(r),pin:r.pin}));
const out=prepare(input,H);process.stdout.write(JSON.stringify(out,null,2)+"\n");process.exitCode=out.failed?1:0;
