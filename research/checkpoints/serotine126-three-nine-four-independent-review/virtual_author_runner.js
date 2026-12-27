function runPublishedAuthorRunner(runner,files){
 let stdout="";const process={stdout:{write:t=>{stdout+=t;}},exitCode:0};
 const fs={readFileSync:(path,encoding)=>{if(encoding!=="utf8")throw Error("Only UTF-8 text is available");const rel=path.replace(/^\/review\//,"");if(typeof files[rel]!=="string")throw Error("Missing text: "+rel);return files[rel];}};
 const path={dirname:p=>p.slice(0,p.lastIndexOf("/")),join:(...xs)=>xs.join("/")};
 const fileURLToPath=url=>url.replace(/^file:\/\//,"");
 const transformed=runner.replace(/^import .+;\r?\n/gm,"").replace("import.meta.url",JSON.stringify("file:///review/reproduce.mjs"));
 new Function("fs","path","fileURLToPath","process",transformed)(fs,path,fileURLToPath,process);
 return{stdout,exitCode:process.exitCode,virtual_filesystem:true,filesystem_writes:0,external_processes:0};
}
