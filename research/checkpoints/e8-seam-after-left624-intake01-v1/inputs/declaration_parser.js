function PythonDeclarations(source){
  const lines=source.split(/(?<=\n)/),starts=[];let off=0;
  for(const line of lines){starts.push(off);off+=line.length;}
  const out=[];
  function headerEnd(at){
    let depth=0,quote=null,triple=false,esc=false,comment=false;
    for(let i=at;i<source.length;i++){
      const c=source[i];
      if(comment){if(c==="\n")comment=false;continue;}
      if(quote){if(esc){esc=false;continue;}if(c==="\\"){esc=true;continue;}if(triple){if(source.slice(i,i+3)===quote.repeat(3)){i+=2;quote=null;triple=false;}}else if(c===quote)quote=null;continue;}
      if(c==="#" ){comment=true;continue;}
      if(c==="'"||c==='"'){quote=c;if(source.slice(i,i+3)===c.repeat(3)){triple=true;i+=2;}continue;}
      if("([{".includes(c))depth++;
      if(")]}".includes(c))depth--;
      if(c===":"&&depth===0)return i+1;
    }
    throw Error("unterminated Python signature");
  }
  for(let i=0;i<lines.length;i++){
    const m=/^([ ]*)(?:async )?def ([A-Za-z_][A-Za-z_0-9]*)\(/.exec(lines[i]);if(!m)continue;
    const indent=m[1].length,start=starts[i]+indent,h=headerEnd(start);
    let end=source.length;
    for(let j=i+1;j<lines.length;j++){
      const line=lines[j];if(!line.trim()||/^\s*#/.test(line))continue;
      const ind=/^ */.exec(line)[0].length;
      if(ind<=indent){end=starts[j];break;}
    }
    if(!(start<h&&h<=end))throw Error("bad complete declaration "+m[2]);
    const parents=out.filter(x=>x.start_utf16<start&&end<=x.end_utf16&&x.indent<indent);
    const parent=parents.sort((a,b)=>b.indent-a.indent)[0];
    out.push({name:m[2],qualified_name:parent?parent.qualified_name+"."+m[2]:m[2],indent,start_utf16:start,header_end_utf16:h,end_utf16:end,header:source.slice(start,h),text:source.slice(start,end)});
  }
  return out;
}