function hydrateThirteenReview(template,refs,read,H){
 const canon=x=>Array.isArray(x)?"["+x.map(canon).join(",")+"]":x&&typeof x==="object"?"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}":JSON.stringify(x),same=(a,b)=>canon(a)===canon(b);
 const C=JSON.parse(JSON.stringify(template)),blobCache=new Map(),bodyCache=new Map();C.files={};
 for(const r of refs){const id=r.commit+":"+r.path;let t=bodyCache.get(id);if(t===undefined){t=read(r);bodyCache.set(id,t);}if(typeof t!=="string")throw Error("UTF8 text missing "+id);
  const old=blobCache.get(r.git_blob);if(old!==undefined&&old!==t)throw Error("Conflicting immutable body "+id);if(old===undefined){if(!same(H(t),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}))throw Error("Whole-body pin "+id);blobCache.set(r.git_blob,t);}
  if(r.group==="core")C.files[r.key]=t;
  else if(r.group==="documentary")C.documentary_reads[r.key].content=t;
  else if(r.group==="historical_before")C.inherited_before_reads[r.key].content=t;
  else if(r.group==="original_role"){const x=C.origin_paths.find(x=>x.label===r.key);if(!x||x.commit!==r.commit||x.path!==r.path||x.expected_blob!==r.git_blob||x.expected_bytes!==r.bytes||x.expected_sha256!==r.sha256)throw Error("Original role "+r.key);x.complete_bytes_equal=true;}
  else throw Error("Unknown input group");
 }
 const P="preparation/thirteen_pending/",F=C.files,man=JSON.parse(F[P+"INPUTS_MANIFEST.json"]);
 const parts=man.parts.map(x=>{const t=F[P+x.file];if(!same(H(t),x.pin))throw Error("Author input part "+x.file);return t;});
 const text0=parts.join("");if(!same(H(text0),man.complete_input_pin))throw Error("Complete author input");C.author_inputs=JSON.parse(text0);
 const runner=F[P+"reproduce.mjs"],imports=['import fs from "node:fs";','import path from "node:path";','import {fileURLToPath} from "node:url";'];
 let body=runner;for(const line of imports){if(!body.includes(line+"\n"))throw Error("Author runner import");body=body.replace(line+"\n","");}
 if(body.split("import.meta.url").length!==2)throw Error("Author module URL");body=body.replace("import.meta.url","__moduleURL");
 const reads=[],logs=[],vfs={readFileSync(path,encoding){if(encoding!=="utf8"||!Object.hasOwn(F,path))throw Error("Read-only author file "+path);reads.push(path);return F[path];}};
 const pathApi={dirname:p=>p.slice(0,p.lastIndexOf("/")),join:(...v)=>v.join("/").replace(/\/+/g,"/")};
 const R=Function("fs","path","fileURLToPath","console","__moduleURL",body+"\nreturn R;")(vfs,pathApi,u=>u,{log:x=>logs.push(x)},P+"reproduce.mjs");
 const msg=JSON.parse(logs[0]);if(logs.length!==1||msg.checks_failed!==0||Object.entries(R.files).some(([n,t])=>F[n]!==t))throw Error("Actual author output");
 C.author_reproduction={...C.author_reproduction,...msg,exact_file_equality:true,mismatches:[],logs,files_read:reads,runner_imports:imports,execution:"Complete published runner body with read-only virtual fs/path/URL imports; no file writes, Lean, native, originals or network."};
 return C;
}
