"use strict";
const fs=require("node:fs"),path=require("node:path"),{H}=require("./evidence_utils.cjs"),{prepare}=require("./verify_source.js");
const refs=JSON.parse(fs.readFileSync(path.join(__dirname,"INPUT_REFERENCES.json"),"utf8")),input={};
function read(r){const text=fs.readFileSync(path.join(__dirname,r.file),"utf8"),pin=H(text);for(const k of["bytes","sha256","git_blob"])if(pin[k]!==r.pin[k])throw Error("pin mismatch: "+r.file);if(r.extract){const a=text.indexOf(r.extract.start),b=text.indexOf(r.extract.end,a);if(a<0||b<a)throw Error("missing extraction");return text.slice(a,b);}return r.json?JSON.parse(text):text;}
for(const[k,r]of Object.entries(refs.files))input[k]=read(r);
input.suppliers=refs.suppliers.map(r=>({key:r.key,module:r.module,body:read(r),pin:r.pin}));
const result=prepare(input,H);process.stdout.write(JSON.stringify(result,null,2)+"\n");process.exitCode=result.failed?1:0;
