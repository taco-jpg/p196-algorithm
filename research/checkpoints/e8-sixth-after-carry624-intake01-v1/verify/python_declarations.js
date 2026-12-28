function pythonTopDeclarations(text,G){
 let quote=null,escape=false,depth=0,offset=0;const tops=[];
 for(const line of text.match(/[^\n]*\n|[^\n]+$/g)||[]){
  const trimmed=line.trim();if(!quote&&depth===0&&trimmed&&!/^[ \t]/.test(line)){tops.push({start:offset,line,definition:/^def ([A-Za-z_]\w*)\(/.exec(line)});}
  for(let i=0;i<line.length;i++){const c=line[i];if(quote){if(escape){escape=false;continue;}if(c==="\\"){escape=true;continue;}if(line.slice(i,i+quote.length)===quote){i+=quote.length-1;quote=null;}continue;}if(c==="#")break;if(c==="'"||c==='"'){const q=line.slice(i,i+3)===c.repeat(3)?c.repeat(3):c;quote=q;i+=q.length-1;continue;}if("([{".includes(c))depth++;else if(")]}".includes(c))depth--;}offset+=line.length;
 }
 if(quote||depth!==0)throw Error("unbalanced Python lexical source");
 return tops.filter(x=>x.definition).map(t=>{const next=tops.find(x=>x.start>t.start),rawEnd=next?next.start:text.length;let end=rawEnd;while(end>t.start&&/\s/.test(text[end-1]))end--;if(text[end]==="\n")end++;let q=null,esc=false,dep=0,headerEnd=-1;for(let i=t.start;i<end;i++){const c=text[i];if(q){if(esc)esc=false;else if(c==="\\")esc=true;else if(c===q)q=null;continue;}if(c==="'"||c==='"'){q=c;continue;}if("([{".includes(c))dep++;else if(")]}".includes(c))dep--;else if(c===":"&&dep===0){headerEnd=i+1;break;}}if(headerEnd<t.start||headerEnd>end)throw Error("invalid function header");const definition=text.slice(t.start,end),header=text.slice(t.start,headerEnd);return {name:t.definition[1],start_utf16:t.start,header_end_utf16:headerEnd,definition_end_utf16:end,header,header_pin:G.textPin(header),definition,definition_pin:G.textPin(definition)};});
}
