function pythonFunctionSpans(source) {
  const lines=source.match(/[^\n]*\n|[^\n]+$/g)||[];
  const found=[];
  for(let start=0;start<lines.length;start++){
    const m=/^([ \t]*)def ([A-Za-z_][A-Za-z0-9_]*)\(/.exec(lines[start]);if(!m)continue;
    const depth=m[1].length;let end=start+1;
    while(end<lines.length){
      const line=lines[end],content=line.trim();
      if(content&&!content.startsWith("#")&&line.match(/^[ \t]*/)[0].length<=depth)break;
      end++;
    }
    while(end>start+1&&!lines[end-1].trim())end--;
    found.push({name:m[2],depth,source:lines.slice(start,end).join("")});
  }return found;
}