function runAuthorReturned(input) {
 const files=Object.fromEntries(Object.entries(input.records).filter(([k])=>k.startsWith("author/")).map(([k,v])=>[k.slice(7),v.content]));
 let body=files["reproduce.mjs"];
 const imports=['import fs from "node:fs";','import path from "node:path";','import {fileURLToPath} from "node:url";','import {execFileSync} from "node:child_process";'];
 for(const x of imports){if(body.split(x).length!==2)throw Error("Author import mismatch");body=body.replace(x,"");}
 if(body.split("import.meta.url").length!==2)throw Error("Author module URL mismatch");
 body=body.replace("import.meta.url","moduleURL");
 const reads=[],gits=[],out=[];
 const fs={readFileSync:(p,enc)=>{if(enc!=="utf8"||!p.startsWith("/author/"))throw Error("Author file boundary");const k=p.slice(8);if(!Object.hasOwn(files,k))throw Error("Unbound author file");reads.push(k);return files[k];}};
 const path={dirname:p=>p.slice(0,p.lastIndexOf("/")),join:(a,b)=>a+"/"+b};
 const fileURLToPath=x=>{if(x!=="file:///author/reproduce.mjs")throw Error("Author URL boundary");return "/author/reproduce.mjs";};
 const B=JSON.parse(files["INPUT_BINDINGS.json"]),c=input.candidate;
 const sources={source:files[c.source_file],audit:files[c.audit_file],parent:input.records.parent.content,foundation:input.records.foundation.content};
 const execFileSync=(cmd,args,opt)=>{
  if(cmd!=="git"||args.length!==2||args[0]!=="show"||opt.encoding!=="utf8"||opt.maxBuffer!==4*1024*1024)throw Error("Author subprocess boundary");
  const k=Object.keys(B.files).find(k=>B.files[k].commit+":"+B.files[k].path===args[1]);if(!k)throw Error("Unknown author Git address");gits.push(k);return sources[k];
 };
 const process={stdout:{write:x=>out.push(x)}};
 Function("fs","path","fileURLToPath","execFileSync","process","moduleURL",body)(fs,path,fileURLToPath,execFileSync,process,"file:///author/reproduce.mjs");
 const result=JSON.parse(out.join(""));
 if(JSON.stringify(result)!==JSON.stringify(JSON.parse(files["AUTHOR_CHECKS.json"])))throw Error("Author saved result mismatch");
 return {result,reads,git_input_keys:gits,mode:"COMPLETE_RETURNED_MJS_READ_ONLY_IMPORT_ADAPTER",external_processes:0};
}
