(function(source,G){
 const matches=[...source.matchAll(/^([ \t]*)(def|class) ([A-Za-z_]\w*)[^\n]*/gm)];
 const top=matches.filter(m=>m[1].length===0);
 function headerEnd(start){let quote=null,triple=false,esc=false,level=0;
  for(let i=start;i<source.length;i++){const c=source[i];if(quote){if(esc){esc=false;continue;}if(c==="\\"){esc=true;continue;}if(triple&&source.slice(i,i+3)===quote.repeat(3)){quote=null;i+=2;triple=false;}else if(!triple&&c===quote)quote=null;continue;}
   if(c==="'"||c==='"'){quote=c;if(source.slice(i,i+3)===c.repeat(3)){triple=true;i+=2;}continue;}if("([{".includes(c))level++;else if(")]}".includes(c))level--;else if(c===":"&&level===0)return i+1;
  }throw Error("header colon missing");
 }
 function endAt(m){const indent=m[1].length,from=m.index;
  if(indent===0){const next=top.find(x=>x.index>from),guard=source.indexOf("\nif __name__",from);return Math.min(next?.index??source.length,guard>=0?guard+1:source.length);}
  const lines=[...source.slice(source.indexOf("\n",headerEnd(from))+1).matchAll(/^.*(?:\n|$)/gm)];const start=source.indexOf("\n",headerEnd(from))+1;
  for(const l of lines){if(!l[0].trim()||l[0].trimStart().startsWith("#"))continue;const space=l[0].match(/^[ \t]*/)[0].length;if(space<=indent)return start+l.index;}return source.length;
 }
 const declarations=matches.map(m=>{const start=m.index,end=endAt(m),he=headerEnd(start),definition=source.slice(start,end),header=source.slice(start,he),parent=top.filter(x=>x.index<start&&endAt(x)>=end).pop();return{name:m[3],kind:m[2],indent:m[1].length,parent:parent?.[3]??null,header_start_utf16:start,header_end_utf16:he,definition_start_utf16:start,definition_end_utf16:end,header,header_pin:G.textPin(header),definition,definition_pin:G.textPin(definition)};});
 return{source:G.textPin(source),top_level:declarations.filter(x=>x.indent===0),nested:declarations.filter(x=>x.indent>0),module_header:source.slice(0,top[0]?.index??source.length)};
})