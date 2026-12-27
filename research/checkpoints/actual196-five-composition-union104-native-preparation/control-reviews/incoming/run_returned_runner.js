function runReturnedFive104Runner(mjs, repositoryTexts, prefix) {
  const reads=[], output=[];
  const normalize=p=>{const out=[];for(const s of p.split("/")){if(!s||s===".")continue;if(s===".."){if(!out.length)throw Error("Escaping repository");out.pop();}else out.push(s);}return "/"+out.join("/");};
  const path={dirname:p=>p.slice(0,p.lastIndexOf("/")),join:(...p)=>normalize(p.join("/")),resolve:(...p)=>normalize(p.join("/"))};
  const adapter={meta_url:"memory://current-review/reproduce.mjs",path,
    fileURLToPath:url=>{if(url!=="memory://current-review/reproduce.mjs")throw Error("Unexpected module URL");return "/repo/"+prefix+"/reproduce.mjs";},
    readFileSync:(absolute,encoding)=>{
      if(encoding!=="utf8"||!absolute.startsWith("/repo/"))throw Error("Read-only UTF8 repository boundary");
      const p=absolute.slice(6);
      if(/\.(olean|log|zip|gz|tar)$/.test(p)||p.includes("/logs/")||!Object.hasOwn(repositoryTexts,p))throw Error("Unmapped or disallowed text read: "+p);
      reads.push(p);return repositoryTexts[p];
    }};
  const frames=[
    ['import { readFileSync } from "node:fs";','const readFileSync = adapter.readFileSync;'],
    ['import { fileURLToPath } from "node:url";','const fileURLToPath = adapter.fileURLToPath;'],
    ['import path from "node:path";','const path = adapter.path;'],
    ['import.meta.url','adapter.meta_url']
  ];
  let adapted=mjs;
  for(const [before,after] of frames){if(adapted.split(before).length-1!==1)throw Error("Runner adapter frame not unique");adapted=adapted.replace(before,after);}
  Function("adapter","console",adapted)(adapter,{log:x=>output.push(String(x))});
  return {outputs:output,read_count:reads.length,read_paths:reads,qualification:"The complete published MJS executes with only three read-only Node built-in adapters and its module URL supplied. There is no filesystem/network/process access beyond exact mapped ordinary strings; all checker and runner statements are unchanged."};
}
