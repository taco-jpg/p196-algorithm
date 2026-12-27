function reproduceCurrentAuthor(E){
 const original=E.original_author_files,current=E.current.author_files,virtual={};
 for(const [name,text] of Object.entries(original))virtual["/packet/"+name]=text;
 for(const [name,text] of Object.entries(current))virtual["/packet/"+name]=text;
 const reads=[],writes=[];
 class MemoryURL{constructor(rel,base){let p=String(base).replace(/^file:\/\//,"");let s=String(rel);p=s.startsWith("/")?s:p.slice(0,p.lastIndexOf("/")+1)+s;const out=[];for(const x of p.split("/")){if(!x||x===".")continue;if(x==="..")out.pop();else out.push(x);}this.path="/"+out.join("/");}toString(){return "file://"+this.path;}}
 const readFileSync=(url,encoding)=>{const p=typeof url==="string"?url:url.path;if(encoding!=="utf8"||!(p in virtual))throw Error("Unapproved static read "+p);reads.push(p);return virtual[p];};
 const runner=current["revision-r1/reproduce.mjs"],line='import {readFileSync} from "node:fs";\n';
 if(!runner.startsWith(line))throw Error("Unexpected runner import");
 const body=runner.replace(line,"").replaceAll("import.meta.url",'"file:///packet/revision-r1/reproduce.mjs"');
 Function("readFileSync","URL","process",body)(readFileSync,MemoryURL,{stdout:{write:x=>writes.push(x)}});
 return {schema:"p196-retained-text-esm-reproduction-v1",status:"PASS",runner_path:"revision-r1/reproduce.mjs",adapter:"Only node:fs/readFileSync, URL resolution, import.meta.url and stdout are supplied from complete retained UTF-8 text; runner body otherwise exact.",full_runner:true,read_paths:reads,stdout:writes.join(""),old_author_checker_executed:false,scalar_enumeration_reexecutions:0,native_invocations:0};
}
