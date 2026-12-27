function runRoutingReviewReturned(program,files,refs,texts){
 const imports=program.match(/^import .*;$/gm)||[];
 if(JSON.stringify(imports)!==JSON.stringify(['import { readFileSync } from "node:fs";','import { execFileSync } from "node:child_process";']))throw Error("Unexpected review imports");
 const allowed=Object.fromEntries(refs.map(r=>[r.commit+":"+r.path,r.git_blob])),reads=[],gitReads=[],output=[];
 class PacketURL{
  constructor(n,b){const s=String(n);if(s.startsWith("file:///review/"))this.href=s;else if(s==="./")this.href="file:///review/";else {if(s.startsWith("/")||s.includes(".."))throw Error("Review path outside packet");this.href="file:///review/"+s;}this.pathname=this.href.slice("file://".length);}
  toString(){return this.href;}
 }
 const read=(u,enc)=>{if(enc!=="utf8")throw Error("Unexpected encoding");const p=String(u).replace(/^file:\/\/\/review\//,"");if(!(p in files))throw Error("Missing complete review file "+p);reads.push(p);return files[p];};
 const git=(exe,args,opts)=>{if(exe!=="git"||args.length!==2||args[0]!=="show"||opts.encoding!=="utf8"||!(args[1] in allowed))throw Error("Non-read-only or unbound Git call");gitReads.push(args[1]);return texts[allowed[args[1]]];};
 const body=program.replace(/^import .*;\n/gm,"").replaceAll("import.meta.url",JSON.stringify("file:///review/reproduce.mjs"));
 Function("readFileSync","execFileSync","URL","process","console",body)(read,git,PacketURL,{argv:[]},{log:t=>output.push(JSON.parse(t))});
 return{status:"PASS",complete_program_executed:true,external_processes:0,read_count:reads.length,git_text_reads:gitReads.length,output,reads,gitReads};
}
