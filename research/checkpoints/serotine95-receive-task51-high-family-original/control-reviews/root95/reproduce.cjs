"use strict";
const fs=require("node:fs"),path=require("node:path"),{H}=require("./hash_runtime.cjs"),{checkCurrentReceiver}=require("./check_current.cjs");
const read=p=>fs.readFileSync(p,"utf8"),base=path.resolve(__dirname,"../.."),loc=JSON.parse(read(path.join(__dirname,"INPUT_REFERENCE.json")));
const raw=read(path.join(base,"author_checks/INPUTS_MANIFEST.json")),manifest=JSON.parse(raw);
if(H(raw).git_blob!==loc.manifest_pin.git_blob)throw Error("manifest pin");
const parts=manifest.parts.map(p=>{const t=read(path.join(base,"author_checks",p.path)),h=H(t);if(h.bytes!==p.bytes||h.sha256!==p.sha256||h.git_blob!==p.git_blob)throw Error("part pin "+p.path);return JSON.parse(t);}).sort((a,b)=>a.index-b.index);
const joined=parts.map(p=>p.content).join("");if(H(joined).sha256!==loc.assembled_input_pin.sha256)throw Error("assembled pin");
const I=JSON.parse(joined),E=JSON.parse(read(path.join(__dirname,"ACTUAL_EVIDENCE.json"))),serde=require("../../construction/serialization.cjs");
const result=checkCurrentReceiver(I,E,H,serde);process.stdout.write(JSON.stringify(result,null,2)+"\n");if(result.failed)process.exitCode=1;
