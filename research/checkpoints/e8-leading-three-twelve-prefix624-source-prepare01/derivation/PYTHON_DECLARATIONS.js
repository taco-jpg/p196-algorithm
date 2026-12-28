function pythonDeclarations(text) {
 const matches=[...text.matchAll(/^def ([A-Za-z_]\w*)\(/gm)],out=[];
 const main=text.indexOf('\nif __name__');
 for(let k=0;k<matches.length;k++){
  const start=matches[k].index,end=matches[k+1]?.index??(main>=start?main:text.length);
  let depth=0,quote=null,escape=false,headerEnd=-1;
  for(let j=start;j<end;j++){const ch=text[j];if(quote){if(escape){escape=false;continue;}if(ch==="\\"){escape=true;continue;}if(ch===quote)quote=null;continue;}
   if(ch==="'"||ch==='"'){quote=ch;continue;}if("([{".includes(ch))depth++;else if(")]}".includes(ch))depth--;else if(ch===":"&&depth===0){headerEnd=j+1;break;}}
  if(headerEnd<0||headerEnd>end)throw Error("Invalid complete signature "+matches[k][1]);
  const header=text.slice(start,headerEnd),definition=text.slice(start,end);
  if(!definition.startsWith(header))throw Error("Signature containment");
  out.push({name:matches[k][1],start_utf16:start,header_end_utf16:headerEnd,end_utf16:end,header,definition});
 }
 return out;
}
