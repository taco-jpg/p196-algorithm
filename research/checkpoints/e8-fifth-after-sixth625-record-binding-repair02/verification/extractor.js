function extractPythonDefinitions(text,pin){
 const lines=text.match(/[^\n]*\n|[^\n]+$/g)||[],offsets=[];let at=0;for(const l of lines){offsets.push(at);at+=l.length;}
 function signatureEnd(start){let depth=0,quote=null,escape=false;for(let x=start;x<text.length;x++){const c=text[x];if(quote){if(escape)escape=false;else if(c==="\\")escape=true;else if(c===quote)quote=null;continue;}if(c==="'"||c==='"'){quote=c;continue;}if("([{".includes(c))depth++;else if(")]}".includes(c))depth--;else if(c===":"&&depth===0)return x+1;}throw Error("unterminated Python signature");}
 const rows=[];
 for(let i=0;i<lines.length;i++){
  const m=/^( *)def ([A-Za-z_][A-Za-z0-9_]*)\(/.exec(lines[i]);if(!m)continue;
  const indent=m[1].length,headerStart=offsets[i]+indent,headerEnd=signatureEnd(headerStart),header=text.slice(headerStart,headerEnd);let lastHeader=i;while(lastHeader+1<lines.length&&offsets[lastHeader+1]<headerEnd)lastHeader++;
  let j=lastHeader+1;while(j<lines.length){const line=lines[j],trim=line.trim();if(trim&&!trim.startsWith("#")){const n=/^ */.exec(line)[0].length;if(n<=indent)break;}j++;}
  const end=j<lines.length?offsets[j]:text.length;
  rows.push({name:m[2],indent,line:i+1,start_utf16:offsets[i],header_start_utf16:headerStart,header_end_utf16:headerEnd,end_utf16:end,header,header_pin:pin(header),body:text.slice(offsets[i],end),body_pin:pin(text.slice(offsets[i],end))});
 }
 for(const row of rows){const parents=rows.filter(p=>p.start_utf16<row.start_utf16&&p.end_utf16>=row.end_utf16&&p.indent<row.indent).sort((a,b)=>b.indent-a.indent);row.qualified_name=parents.length?parents[0].name+"."+row.name:row.name;}
 return rows;
}
