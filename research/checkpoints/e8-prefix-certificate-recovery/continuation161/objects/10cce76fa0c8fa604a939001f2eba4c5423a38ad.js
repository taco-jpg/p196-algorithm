function exactTopLevelDefinitionSpans(source,G){
 const starts=[...source.matchAll(/^def\s+([A-Za-z_][A-Za-z_0-9]*)\s*\(/gm)];
 return starts.map((m,i)=>{
  const start=m.index,end=i+1<starts.length?starts[i+1].index:source.length;
  let depth=0,quote=null,escape=false,headerEnd=-1;
  for(let j=start;j<end;j++){
   const c=source[j];
   if(quote){if(escape){escape=false;continue;}if(c==="\\"){escape=true;continue;}if(c===quote)quote=null;continue;}
   if(c==="'"||c==='"'){quote=c;continue;}
   if("([{".includes(c)){depth++;continue;}
   if(")]}".includes(c)){depth--;if(depth<0)throw Error("unbalanced signature");continue;}
   if(c===":"&&depth===0){headerEnd=j+1;break;}
  }
  if(headerEnd<0)throw Error("missing signature colon "+m[1]);
  const text=source.slice(start,end),header=source.slice(start,headerEnd);
  return{name:m[1],start_utf16:start,end_utf16:end,header_end_utf16:headerEnd,header,text,pin:G.textPin(text)};
 });
}