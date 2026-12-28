"use strict";
function runReturnedRoot(mjs,files,texts,actualCore){
 const modules={};
 for(const n of ["hash_runtime.cjs","check_root.cjs"]){const m={exports:{}};new Function("module","exports",files[n])(m,m.exports);modules["./"+n]=m.exports;}
 const createRequire=()=>n=>{if(!(n in modules))throw Error("Unlisted require");return modules[n];};
 const URL=function(n,b){if(n!=="./INPUT_MANIFEST.json"||b!=="file:///root-review/reproduce.mjs")throw Error("Unlisted URL");this.name="INPUT_MANIFEST.json";};
 const fs={readFileSync:(p,e)=>{if(p?.name!=="INPUT_MANIFEST.json"||e!=="utf8")throw Error("Unlisted file read");return files["INPUT_MANIFEST.json"];}};
 const manifest=JSON.parse(files["INPUT_MANIFEST.json"]);
 const origins=new Map(Object.entries(manifest.ordinary_inputs).map(([id,o])=>[o.commit+":"+o.path,id]));
 const execFileSync=(cmd,args,opts)=>{
  if(cmd!=="git"||opts.encoding!=="utf8")throw Error("Unlisted command");
  if(args.length===2&&args[0]==="show"&&origins.has(args[1])&&opts.maxBuffer===8388608)return texts[origins.get(args[1])];
  if(JSON.stringify(args)===JSON.stringify(["show","--no-patch","--format=%H%n%T%n%P",manifest.source_commit]))
   return actualCore.sha+"\n"+actualCore.tree.sha+"\n"+actualCore.parents.map(x=>x.sha).join(" ")+"\n";
  throw Error("Unlisted immutable Git read");
 };
 let output="";const process={stdout:{write:s=>{output+=s;}},exitCode:0};
 const body=mjs.replace(/^#![^\n]*\n/,"").replace(/^import .*;\n/gm,"").replaceAll("import.meta.url",JSON.stringify("file:///root-review/reproduce.mjs"));
 new Function("fs","createRequire","execFileSync","URL","process",body)(fs,createRequire,execFileSync,URL,process);
 return{result:JSON.parse(output),exit_code:process.exitCode,whole_returned_mjs_evaluated:true,adapter:"complete immutable Git bodies supplied from authenticated ordinary tool readbacks",native_processes:0,archive_requests:0,actual_parser_invocations:0};
}
module.exports={runReturnedRoot};
