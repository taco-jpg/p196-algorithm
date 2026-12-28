function pythonDeclarations(text,G){
 const lines=text.match(/.*(?:\n|$)/g).filter(Boolean),offsets=[];let p=0;for(const line of lines){offsets.push(p);p+=line.length;}offsets.push(p);
 const out=[];
 for(let i=0;i<lines.length;i++){
  const m=/^([ \t]*)def ([A-Za-z_]\w*)\(/.exec(lines[i]);if(!m)continue;
  const indent=m[1].length,start=offsets[i];let depth=0,quote=null,esc=false,hend=-1;
  for(let z=start;z<text.length;z++){const c=text[z];if(quote){if(esc)esc=false;else if(c==="\\")esc=true;else if(c===quote)quote=null;continue;}
   if(c==="'"||c==='"'){quote=c;continue;}if("([{".includes(c))depth++;if(")]}".includes(c))depth--;if(c===":"&&depth===0){hend=z+1;break;}
  }
  if(hend<0)throw Error("header "+m[2]);
  let j=i+1;while(j<lines.length){const s=lines[j];if(s.trim()&&!s.trimStart().startsWith("#")&&(s.match(/^[ \t]*/)[0].length<=indent))break;j++;}
  const end=offsets[j],header=text.slice(start,hend),definition=text.slice(start,end);
  if(hend>end)throw Error("header containment "+m[2]);
  out.push({name:m[2],indent,start_utf16:start,header_end_utf16:hend,end_utf16:end,header,definition,header_pin:G.textPin(header),definition_pin:G.textPin(definition)});
 }
 return out;
}