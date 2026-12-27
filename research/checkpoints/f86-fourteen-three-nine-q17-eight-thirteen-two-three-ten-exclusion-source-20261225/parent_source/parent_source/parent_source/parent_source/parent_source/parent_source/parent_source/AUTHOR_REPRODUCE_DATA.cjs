"use strict";
const fs=require("fs"),path=require("path");
const root=path.resolve(process.argv[2]),out=path.resolve(process.argv[3]);
const read=p=>fs.readFileSync(path.join(root,p),"utf8");
const recipe=JSON.parse(read("AUTHOR_DATA_INPUT_RECIPE.json"));
const files={};for(const r of recipe.rows)files[r.path]=read(r.path);
const H=new Function(read("AUTHOR_HASH_HELPERS.js")+"\nreturn {fingerprint,canon,utf8,sha1bytes,sha256bytes,buildGitTree,hashEntries};")();
for(const r of recipe.rows){const p=H.fingerprint(files[r.path]);for(const k of ["bytes","sha256","git_blob_sha1","mode"])if(p[k]!==r[k])throw new Error("Input mismatch: "+r.path+" "+k);}
const verify=new Function(read("AUTHOR_DATA_CHECKER.js")+"\nreturn verifyQ17EightPacket;")();
const result=verify(files,H),text=H.canon(result)+"\n";fs.writeFileSync(out,text);
const sealed=path.join(root,"AUTHOR_DATA_CHECKS.json");if(fs.existsSync(sealed)&&fs.readFileSync(sealed,"utf8")!==text)throw new Error("Sealed author report differs");
if(result.failed.length)process.exitCode=1;
console.log(JSON.stringify({status:result.status,checks:result.check_count,failed:result.failed.length,bytes:Buffer.byteLength(text,"utf8")}));
