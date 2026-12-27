function pythonBlocks(text,pin,path,H){
 const lines=text.split("\n"), starts=[];let offset=0;for(const line of lines){starts.push(offset);offset+=line.length+1;}
 function record(i,indent,qualifier){
  let first=i;while(first>0&&lines[first-1].startsWith(" ".repeat(indent)+"@"))first--;
  let end=i+1;while(end<lines.length){const line=lines[end];if(line.trim()!==""&&!line.startsWith(" ".repeat(indent+1)))break;end++;}
  const start=starts[first],stop=end<starts.length?starts[end]:text.length;
  const full=text.slice(start,stop).trimEnd(), name=/^\s*(?:def|class)\s+([A-Za-z_]\w*)/.exec(lines[i])[1];
  const split=full.indexOf("\n",full.indexOf(lines[i]));if(split<0)throw Error("header "+name);
  const type=full.slice(0,split),separator="\n",body=full.slice(split+1);
  return {name:qualifier+name,kind:lines[i].trimStart().startsWith("class ")?"class":"function",source_file:path,
   source_pin:pin,start_byte:H.utf8(text.slice(0,start)).length,end_byte:H.utf8(text.slice(0,start+full.length)).length,
   full,type,separator,body,full_pin:H.pin(full),type_pin:H.pin(type),body_pin:H.pin(body)};
 }
 const top=[];for(let i=0;i<lines.length;i++)if(/^(?:def|class) [A-Za-z_]\w*/.test(lines[i]))top.push(record(i,0,""));
 const methods=[];for(const c of top.filter(r=>r.kind==="class")){
  const start=lines.findIndex((line,i)=>starts[i]===c.start_byte||starts[i]===text.indexOf(c.full));
  const endChar=text.indexOf(c.full)+c.full.length;
  for(let i=Math.max(0,start+1);i<lines.length&&starts[i]<endChar;i++)if(/^    def [A-Za-z_]\w*/.test(lines[i]))methods.push(record(i,4,c.name+"."));
 }
 return {top,methods};
}
