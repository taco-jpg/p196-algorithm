(()=>{
function maskLean(source,maskStrings=false){
 let out="",i=0,block=0,string=false;
 while(i<source.length){
  const c=source[i],n=source[i+1];
  if(block){if(c==="/"&&n==="-"){out+="  ";i+=2;block++;continue;}if(c==="-"&&n==="/"){out+="  ";i+=2;block--;continue;}out+=c==="\n"?"\n":" ";i++;continue;}
  if(string){if(c==="\\"){out+=maskStrings?"  ":source.slice(i,i+2);i+=2;continue;}if(c==='"'){out+=maskStrings?" ":c;string=false;i++;continue;}out+=maskStrings&&c!=="\n"?" ":c;i++;continue;}
  if(c==="/"&&n==="-"){out+="  ";i+=2;block=1;continue;}
  if(c==="-"&&n==="-"){while(i<source.length&&source[i]!=="\n"){out+=" ";i++;}continue;}
  if(c==='"'){string=true;out+=maskStrings?" ":c;i++;continue;}
  out+=c;i++;
 }
 if(block||string)throw Error("Unterminated Lean comment or string");
 return out;
}
function sourceFacts(source){
 const clean=maskLean(source);
 const imports=[...clean.matchAll(/^import[ \t]+([A-Za-z_][A-Za-z_0-9.']*)[ \t]*$/gm)].map(x=>x[1]);
 const audits=[...clean.matchAll(/^#print[ \t]+axioms[ \t]+([A-Za-z_][A-Za-z_0-9.']*)[ \t]*$/gm)].map(x=>x[1]);
 const bodies=[...clean.matchAll(/^(?:(?:private|protected|noncomputable)\s+)*(?:theorem|lemma)\s+([A-Za-z_][A-Za-z_0-9']*)/gm)].map(x=>x[1]);
 const declarations=[...clean.matchAll(/^(?:(private|protected|noncomputable)\s+)?(theorem|lemma|def|abbrev)\s+([A-Za-z_][A-Za-z_0-9']*)/gm)];
 const boundary=[...clean.matchAll(/^(?:(?:private|protected|noncomputable)\s+)*(?:theorem|lemma|def|abbrev|macro|namespace|end|open|set_option|#print)\b/gm)].map(x=>x.index);
 const decl=declarations.map(m=>{
   let end=boundary.find(i=>i>m.index)??source.length;
   const tail=clean.slice(m.index,end).search(/\s*$/);end=m.index+tail;
   let assignment=clean.indexOf(":=",m.index);
   if(assignment<0||assignment>end){const branch=/^[ \\t]*\\|/m.exec(clean.slice(m.index,end));if(!branch)throw Error("Missing assignment or equation pattern "+m[3]);assignment=m.index+branch.index;}
   return{name:m[3],kind:m[2],private:m[1]==="private",start:m.index,end,
    complete:source.slice(m.index,end),header:source.slice(m.index,assignment).trimEnd()};
 });
 return{imports,audits,bodies,declarations:decl,settings:clean.split("\n").filter(x=>x.startsWith("set_option ")),namespaces:clean.split("\n").filter(x=>x.startsWith("namespace ")||x.startsWith("end ")),clean};
}
return{maskLean,sourceFacts};
})()

