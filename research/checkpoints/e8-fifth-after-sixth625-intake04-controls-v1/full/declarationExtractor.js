(function CompletePythonDeclarations(text,G){
 const starts=[...text.matchAll(/^def ([A-Za-z_][A-Za-z0-9_]*)\(/gm)].map(m=>({name:m[1],start:m.index}));
 const footer=text.search(/^if __name__\s*==/m);
 return starts.map((d,i)=>{
  const end=i+1<starts.length?starts[i+1].start:(footer>=d.start?footer:text.length);
  let quote=null,escape=false,depth=0,headerEnd=-1;
  for(let p=d.start;p<end;p++){
   const c=text[p];
   if(quote){if(escape){escape=false;continue;}if(c==="\\"){escape=true;continue;}if(c===quote)quote=null;continue;}
   if(c==="'"||c==='"'){quote=c;continue;}
   if("([{".includes(c)){depth++;continue;}
   if(")]}".includes(c)){depth--;if(depth<0)throw Error("Unbalanced signature "+d.name);continue;}
   if(c===":"&&depth===0){headerEnd=p+1;break;}
  }
  if(headerEnd<0)throw Error("No complete signature "+d.name);
  const body=text.slice(d.start,end),header=text.slice(d.start,headerEnd);
  return {...d,end,header_end:headerEnd,header,text:body,pin:G.textPin(body),header_pin:G.textPin(header)};
 });
})
