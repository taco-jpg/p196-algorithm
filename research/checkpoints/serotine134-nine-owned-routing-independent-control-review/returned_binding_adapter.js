
function runRoutingBindingReturned(program,visible,coreTexts,B,E,coreSha){
 const imports=program.match(/^import .*;$/gm)||[];
 if(JSON.stringify(imports)!==JSON.stringify(['import { readFileSync } from "node:fs";','import { execFileSync } from "node:child_process";']))throw Error("Unexpected imports");
 const reads=[],gitReads=[],output=[],moduleURL="file:///packet/routing_revision/reproduce.mjs";
 class BoundURL{
  constructor(name,base){
   const root=typeof base==="string"?base:base.href;
   if(!root.startsWith("file:///packet/")||typeof name!=="string"||/^[A-Za-z]+:/.test(name)||name.startsWith("/"))throw Error("Unbound URL");
   const initial=root.slice(7).split("/");initial.pop();for(const s of name.split("/")){if(!s||s===".")continue;if(s==="..")initial.pop();else initial.push(s);}
   this.pathname=initial.join("/")+(name.endsWith("/")?"/":"");this.href="file://"+this.pathname;
   if(!this.pathname.startsWith("/packet/"))throw Error("Escaped packet");
  }
 }
 const readFileSync=(url,encoding)=>{if(encoding!=="utf8"||!url.pathname.startsWith("/packet/"))throw Error("Unbound text read");const n=url.pathname.slice(8);if(typeof visible[n]!=="string")throw Error("Missing visible text "+n);reads.push(n);return visible[n];};
 const execFileSync=(command,args,options)=>{
  if(command!=="git"||args.length!==2||args[0]!=="show"||options.encoding!=="utf8"||options.maxBuffer!==8*1024*1024)throw Error("Unbound process request");
  const selector=args[1],colon=selector.indexOf(":"),commit=selector.slice(0,colon),path=selector.slice(colon+1),rel=path.slice(E.prefix.length+1);
  if(!path.startsWith(E.prefix+"/"))throw Error("Unbound repository path");
  let text;if(commit===E.base){const reference=E.baseline_text_references.find(r=>r.path===path);if(!reference)throw Error("Unlisted baseline text");text=B[rel];}
  else if(commit===coreSha)text=coreTexts[rel];else throw Error("Unbound immutable commit");
  if(typeof text!=="string")throw Error("Missing immutable text");gitReads.push({commit,path});return text;
 };
 const body=program.replace(/^import .*;\n/gm,"").replaceAll("import.meta.url","moduleURL");
 Function("readFileSync","execFileSync","URL","console","moduleURL","process",body)(readFileSync,execFileSync,BoundURL,{log:x=>output.push(x)},moduleURL,{argv:[]});
 return{imports,reads,gitReads,output,external_processes:0,adapter_scope:"Exact published MJS, with fs and git-show reads resolved only to complete authenticated immutable text maps."};
}
