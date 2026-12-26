"use strict";
const fs=require("node:fs"),path=require("node:path");
const dir=__dirname,read=n=>fs.readFileSync(path.join(dir,n),"utf8");
const U=new Function(read("evidence_utilities.js")+"\nreturn makeEvidenceUtilities;")()();
const G=new Function(read("streaming_digests.js")+"\nreturn makeStreamingDigests;")()();
const pin=t=>{const b=U.utf8encode(t),h=G.gitCreate(b.length);G.update(h,b);return{bytes:b.length,sha256:U.sha256(b),git_blob:G.finish(h)};};
const manifest=JSON.parse(read("REVIEW_INPUTS_MANIFEST.json"));
const texts=manifest.parts.map(p=>{const t=read(p.path),q=pin(t);for(const k of Object.keys(q))if(q[k]!==p[k])throw Error("Input fragment mismatch: "+p.path);return t;});
const raw=texts.join(""),whole=pin(raw);for(const k of Object.keys(whole))if(whole[k]!==manifest.whole[k])throw Error("Whole input mismatch");
const regions=new Function(read("python_region_parser.js")+"\nreturn pythonRegions;")();
const declarations=new Function(read("lean_declarations.js")+"\nreturn declarations;")();
const verify=new Function(read("verify_archive_controls.js")+"\nreturn verifyElevenArchive;")();
const result=verify(JSON.parse(raw),U,G,regions,declarations);
process.stdout.write(JSON.stringify(result,null,2)+"\n");
if(result.checks_failed)process.exitCode=1;

