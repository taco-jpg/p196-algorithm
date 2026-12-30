function extractJsBlocks(text,path,pin,H) {
 const chars=text.split(""),mask=chars.slice();let quote=null,line=false,block=false,escape=false;
 for(let i=0;i<chars.length;i++){const c=chars[i],n=chars[i+1];
  if(line){if(c==="\n")line=false;else mask[i]=" ";continue;}
  if(block){mask[i]=c==="\n"?"\n":" ";if(c==="*"&&n==="/"){mask[++i]=" ";block=false;}continue;}
  if(quote){mask[i]=c==="\n"?"\n":" ";if(escape)escape=false;else if(c==="\\")escape=true;else if(c===quote)quote=null;continue;}
  if(c==="/"&&n==="/"){mask[i]=mask[++i]=" ";line=true;continue;}
  if(c==="/"&&n==="*"){mask[i]=mask[++i]=" ";block=true;continue;}
  if(c==='"'||c==="'"||c==="`"){mask[i]=" ";quote=c;}
 }
 const mtext=mask.join(""),out=[];
 for(const m of mtext.matchAll(/(?:async\s+)?function\s+([A-Za-z_$][\w$]*)\s*\([^)]*\)\s*\{/g)){
  const start=m.index,brace=start+m[0].lastIndexOf("{");let depth=1,end=brace+1;
  while(end<mtext.length&&depth){if(mtext[end]==="{")depth++;else if(mtext[end]==="}")depth--;end++;}
  if(depth)throw Error("unclosed "+m[1]);const full=text.slice(start,end);
  out.push({name:m[1],kind:"function",source_file:path,source:pin,span:{start_byte:H.utf8(text.slice(0,start)).length,end_byte:H.utf8(text.slice(0,end)).length},full,signature:text.slice(start,brace),body:text.slice(brace,end),full_pin:H.pin(full)});
 }
 for(const m of mtext.matchAll(/^[ \t]*const\s+([A-Za-z_$][\w$]*)=(?:[A-Za-z_$][\w$]*|\([^\n;]*\))=>[^\n]*;/gm)){
  const lead=m[0].match(/^[ \t]*/)[0].length,start=m.index+lead,end=m.index+m[0].length,full=text.slice(start,end);
  out.push({name:m[1],kind:"const_arrow",source_file:path,source:pin,span:{start_byte:H.utf8(text.slice(0,start)).length,end_byte:H.utf8(text.slice(0,end)).length},full,full_pin:H.pin(full)});
 }
 return out;
}
