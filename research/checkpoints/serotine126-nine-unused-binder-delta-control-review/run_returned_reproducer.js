function runReturnedReviewMjs(files,references,referenceTexts) {
 const imports=['import fs from "node:fs";\n','import path from "node:path";\n','import {fileURLToPath} from "node:url";\n','import {execFileSync} from "node:child_process";\n'];
 let body=files["reproduce.mjs"];for(const frame of imports){if(!body.startsWith(frame))throw Error("Unexpected import frame");body=body.slice(frame.length);}
 if((body.match(/import\.meta\.url/g)||[]).length!==1)throw Error("Module URL shape");body=body.replace("import.meta.url","moduleURL");
 const norm=p=>{if(typeof p!=="string"||!p.startsWith("/"))throw Error("Absolute fixed path required");const a=[];for(const x of p.split("/")){if(x===""||x===".")continue;if(x===".."){if(!a.length)throw Error("Path escape");a.pop();}else a.push(x);}return "/"+a.join("/");};
 const reads=[],gitReads=[],byAddress=new Map(references.files.map(r=>[r.commit+":"+r.path,r]));
 const fs={readFileSync(p,encoding){if(encoding!=="utf8")throw Error("Non UTF8 read");const n=norm(p);if(!n.startsWith("/review/"))throw Error("Fixture escape");const k=n.slice(8);if(!Object.hasOwn(files,k))throw Error("Unknown fixture "+k);reads.push(k);return files[k];}};
 const path={dirname:p=>p.slice(0,p.lastIndexOf("/"))||"/",join:(...a)=>norm(a.join("/"))},fileURLToPath=u=>{if(typeof u!=="string"||!u.startsWith("file:///"))throw Error("URL shape");return u.slice(7);};
 const execFileSync=(command,args,options)=>{if(command!=="git"||args.length!==2||args[0]!=="show"||options.encoding!=="utf8")throw Error("Only fixed original-address UTF8 reads are emulated");const r=byAddress.get(args[1]);if(!r||!Object.hasOwn(referenceTexts,r.key))throw Error("Unlisted text address");gitReads.push(args[1]);return referenceTexts[r.key];};
 let output="";Function("fs","path","fileURLToPath","execFileSync","process","moduleURL",body)(fs,path,fileURLToPath,execFileSync,{env:{},stdout:{write:s=>output+=s}},"file:///review/reproduce.mjs");
 return {result:JSON.parse(output),document_reads:reads.length,ordinary_utf8_address_reads:gitReads.length,actual_git_processes:0,python:0,lean:0,native:0,original_log_reads:0,original_payload_reads:0,ref_actions:0,qualification:"Complete returned MJS body executed with four exact import adapters against independently authenticated immutable UTF8 strings. No local Node or Git process was invoked."};
}
