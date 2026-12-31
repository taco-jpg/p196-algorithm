 function mask(s){
  let out=s.split(""),b=0,line=false,str=false;
  for(let i=0;i<s.length;i++){
   if(line){if(s[i]==="\n")line=false;else out[i]=" ";continue;}
   if(b){if(s.slice(i,i+2)==="/-"){out[i]=out[i+1]=" ";b++;i++;}else if(s.slice(i,i+2)==="-/"){out[i]=out[i+1]=" ";b--;i++;}else if(s[i]!=="\n")out[i]=" ";continue;}
   if(str){if(s[i]==="\\"&&i+1<s.length){out[i]=out[i+1]=" ";i++;}else if(s[i]==='"'){out[i]=" ";str=false;}else if(s[i]!=="\n")out[i]=" ";continue;}
   if(s.slice(i,i+2)==="--"){out[i]=out[i+1]=" ";line=true;i++;}
   else if(s.slice(i,i+2)==="/-"){out[i]=out[i+1]=" ";b=1;i++;}
   else if(s[i]==='"'){out[i]=" ";str=true;}
  }
  if(b||str)throw Error("Unterminated bounded lexical input");return out.join("");
 }
 function top(s,needle,start=0){
  let depth=0;const z=mask(s);
  for(let i=start;i<z.length;i++){if(depth===0&&z.startsWith(needle,i))return i;
   if("([{".includes(z[i]))depth++;else if(")]}".includes(z[i]))depth--;
   if(depth<0)throw Error("Unbalanced top-level input");
  }return -1;
 }
 function args(b){
  const z=mask(b),a=[];let i=0;
  while(i<z.length){if(/\s/.test(z[i])){i++;continue;}
   if(!"({[".includes(z[i]))throw Error("Unexpected binder: "+z.slice(i,i+25));
   let start=i,depth=0;do{if("({[".includes(z[i]))depth++;else if(")}]".includes(z[i]))depth--;i++;if(i>z.length)throw Error("Unclosed binder");}while(depth);
   const group=z.slice(start+1,i-1),colon=top(group,":");
   if(colon<0)throw Error("Unnamed bounded binder "+group);
   a.push(...group.slice(0,colon).trim().split(/\s+/).filter(Boolean));
  }return a;
 }
 function scan(s){
  const z=mask(s),ns=/^namespace ([^\s]+)$/m.exec(z)?.[1];
  if(!ns)throw Error("No owner namespace");
  const marks=[...z.matchAll(/^(?:(private) )?(def|theorem) ([A-Za-z_][A-Za-z_0-9']*)/gm)];
  return marks.map((d,i)=>{
   const start=d.index,next=i+1<marks.length?marks[i+1].index:z.length;
   const stop=/^(?:#print axioms |end(?: |$))/m.exec(z.slice(start,next));
   const end=stop?start+stop.index:next,chunk=s.slice(start,end).trim(),pos=top(chunk,":=");
   if(pos<0)throw Error("Missing declaration assignment "+d[3]);
   const header=chunk.slice(0,pos).trim(),intro=/^(?:private )?(?:def|theorem) [A-Za-z_][A-Za-z_0-9']*/.exec(header)[0];
   const rest=header.slice(intro.length),colon=top(rest,":");
   if(colon<0)throw Error("Missing return type "+d[3]);
   const binders=rest.slice(0,colon).trim(),type=rest.slice(colon+1).trim(),as=args(binders);
   return {name:d[3],kind:d[2],private:!!d[1],qualified:ns+"."+d[3],namespace:ns,header,binders,args:as,arity:as.length,type,body:chunk.slice(pos+2).trim(),declaration:chunk};
  });
 }

return {mask,top,args,scan};