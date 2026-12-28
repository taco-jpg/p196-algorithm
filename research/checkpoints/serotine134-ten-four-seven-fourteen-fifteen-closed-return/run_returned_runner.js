const runReturnedAuthor = function runReturnedAuthor(files,bodies){
 const accesses={own:[],git:[]},I=JSON.parse(files["INPUTS.json"]),allowed=Object.fromEntries(Object.entries(I.references).map(([k,r])=>[r.commit+":"+r.path,k])),logs=[];
 const readFileSync=(path,encoding)=>{if(encoding!=="utf8"||!path.startsWith("review/"))throw Error("undeclared read");const n=path.slice(7);if(!(n in files))throw Error("missing own "+n);accesses.own.push(n);return files[n];};
 const execFileSync=(cmd,args,opts)=>{if(cmd!=="git"||args.length!==2||args[0]!=="show"||opts.encoding!=="utf8"||!(args[1]in allowed))throw Error("undeclared command");const k=allowed[args[1]];if(!(k in bodies))throw Error("missing body");accesses.git.push(k);return bodies[k];};
 let program=files["reproduce.mjs"];
 const imports=['import {readFileSync} from "node:fs";\n','import {execFileSync} from "node:child_process";\n'];
 for(const x of imports){if(program.split(x).length!==2)throw Error("import frame");program=program.replace(x,"");}
 if(/^\s*import /m.test(program))throw Error("unexpected import");
 Function("readFileSync","execFileSync","process","console",program)(readFileSync,execFileSync,{argv:["node","reproduce.mjs","review"]},{log:x=>logs.push(x)});
 if(logs.length!==1)throw Error("summary count");
 return{schema:"p196-r134-complete-returned-author-mjs-result-v1",result:JSON.parse(logs[0]),own_reads:[...new Set(accesses.own)].sort(),ordinary_reads:accesses.git,external_actions:0,readonly_adapter:true};
};
