"use strict";
function runReturnedCustody(mjs,files,ordinaryTexts,evidence){
 const modules={};for(const n of ["hash_runtime.cjs","admit_custody.cjs"]){const m={exports:{}};new Function("module","exports",files[n])(m,m.exports);modules["./"+n]=m.exports;}
 const createRequire=()=>n=>{if(!(n in modules))throw Error("Unlisted import");return modules[n];};
 const URL=function(n,b){if(b!=="file:///custody/reproduce_custody.mjs"||!["./CUSTODY_INPUT_ORIGINS.json","./TERMINAL_RESULT.json"].includes(n))throw Error("Unlisted URL");this.name=n.slice(2);};
 const fs={readFileSync:(p,e)=>{if(e!=="utf8"||!(p?.name in files))throw Error("Unlisted local read");return files[p.name];}};
 const manifest=JSON.parse(files["CUSTODY_INPUT_ORIGINS.json"]);
 const origins=new Map(Object.entries(manifest.ordinary_inputs).map(([k,o])=>[o.commit+":"+o.path,k]));
 const execFileSync=(cmd,args,options)=>{
  if(cmd!=="git"||options.encoding!=="utf8"||options.maxBuffer!==8388608)throw Error("Unlisted command");
  if(args.length===2&&args[0]==="show"&&origins.has(args[1]))return ordinaryTexts[origins.get(args[1])];
  if(args.length===4&&args[0]==="show"&&args[1]==="--no-patch"&&args[2]==="--format=%H%n%T%n%P"){const c=Object.values(evidence.commits).find(x=>x.sha===args[3]);if(!c)throw Error("Unknown commit");return c.sha+"\n"+c.tree.sha+"\n"+c.parents.map(x=>x.sha).join(" ")+"\n";}
  if(args.length===6&&args[0]==="ls-tree"&&args[1]==="-l"&&args[2]==="--full-tree"&&args[3]===evidence.commits.data.tree.sha&&args[4]==="--"){const l=evidence.member_leaves.find(x=>x.path===args[5]);if(!l)throw Error("Unknown member");return "100644 blob "+l.git_blob+" "+l.bytes+"\t"+l.path+"\n";}
  const edges={data:["activation","data"],descriptor:["data","descriptor"],batch:["descriptor","batch"]};
  for(const[k,[before,after]]of Object.entries(edges)){if(JSON.stringify(args)===JSON.stringify(["diff-tree","--no-commit-id","--raw","-r","--no-abbrev",manifest.publication_commits[before],manifest.publication_commits[after]]))return evidence.publication_deltas[k].map(x=>":000000 "+x.after.mode+" "+"0".repeat(40)+" "+x.after.sha+" A\t"+x.path).join("\n")+"\n";}
  throw Error("Unlisted Git read");
 };
 let output="";const process={stdout:{write:s=>{output+=s;}},exitCode:0};
 const body=mjs.replace(/^#![^\n]*\n/,"").replace(/^import .*;\n/gm,"").replaceAll("import.meta.url",JSON.stringify("file:///custody/reproduce_custody.mjs"));
 new Function("fs","createRequire","execFileSync","URL","process",body)(fs,createRequire,execFileSync,URL,process);
 return{result:JSON.parse(output),exit_code:process.exitCode,whole_returned_mjs_evaluated:true,ordinary_git_inputs_adapter:true,receiver_terminal_parser_invocations:0,native_processes:0,opaque_body_reads:0};
}
module.exports={runReturnedCustody};
