"use strict";
const fs=require("node:fs"),path=require("node:path"),url=require("node:url");
(async()=>{
 const root=process.argv[2]||__dirname,manifest=JSON.parse(fs.readFileSync(path.join(root,"INPUTS_MANIFEST.json"),"utf8"));
 const names=["INPUTS_MANIFEST.json","AUTHOR_CONTEXT.json","hash_runtime.cjs","interface_runtime.cjs","check_source.cjs","check_binding.cjs",...manifest.parts.map(x=>x.path)];
 const files=Object.fromEntries(names.map(n=>[n,fs.readFileSync(path.join(root,n),"utf8")]));
 const {reproduce}=await import(url.pathToFileURL(path.join(root,"reproduce.mjs")).href);
 const result=reproduce(files);process.stdout.write(JSON.stringify(result,null,2)+"\n");if(result.checks_failed)process.exitCode=1;
})().catch(e=>{process.stderr.write(String(e.stack||e)+"\n");process.exitCode=1;});
