function pythonDefinitions(source,G){
 const rows=[], starts=[...source.matchAll(/^([ \t]*)def ([A-Za-z_]\w*)\(/gm)];
 for(const m of starts){
  const start=m.index,indent=m[1].length;let depth=0,quote=null,escape=false,headerEnd=-1;
  for(let i=start+m[1].length;i<source.length;i++){
   const ch=source[i];if(quote){if(escape){escape=false;continue;}if(ch==="\\"){escape=true;continue;}if(ch===quote)quote=null;continue;}
   if(ch==="'"||ch==='"'){quote=ch;continue;}if("([{".includes(ch))depth++;else if(")]}".includes(ch))depth--;else if(ch===":"&&depth===0){headerEnd=i+1;break;}
  }
  if(headerEnd<start)throw Error("missing Python signature colon "+m[2]);
  let end=source.length,scan=source.indexOf("\n",headerEnd);
  if(scan<0)scan=source.length;
  const re=/^([ \t]*)(\S[^\n]*)/gm;re.lastIndex=scan+1;let z;
  while((z=re.exec(source))){if(z[2].startsWith("#"))continue;if(z[1].length<=indent){end=z.index;break;}}
  while(end>headerEnd&&(source[end-1]==="\n"||source[end-1]==="\r"))end--;
  const header=source.slice(start,headerEnd),definition=source.slice(start,end);
  if(!(start<=headerEnd&&headerEnd<=end&&definition.startsWith(header)))throw Error("invalid span "+m[2]);
  rows.push({name:m[2],indent,start_utf16:start,header_end_utf16:headerEnd,definition_end_utf16:end,header,definition,header_pin:G.textPin(header),definition_pin:G.textPin(definition)});
 }
 return rows;
}
