function runReturnedAuthor(files){
 const reads=[],logs=[];
 const readFileSync=(path,encoding)=>{if(encoding!=="utf8"||!path.startsWith("author/"))throw Error("Undeclared read");const k=path.slice(7);if(!(k in files))throw Error("Missing returned file "+k);reads.push(k);return files[k];};
 let program=files["reproduce.mjs"],frame='import {readFileSync} from "node:fs";\n';
 if(program.split(frame).length!==2)throw Error("Read-only import frame");program=program.replace(frame,"");
 if(/^\s*import /m.test(program))throw Error("Unexpected import");
 Function("readFileSync","process","console",program)(readFileSync,{argv:["node","reproduce.mjs","author"]},{log:x=>logs.push(x)});
 if(logs.length!==1)throw Error("Summary count");
 return{schema:"p196-complete-returned-author-mjs-v1",result:JSON.parse(logs[0]),whole_returned_files_read:[...new Set(reads)],boundary:"Only full returned own text files; no filesystem, network, Git, Lean or arithmetic enumeration was invoked by this adapter."};
}
