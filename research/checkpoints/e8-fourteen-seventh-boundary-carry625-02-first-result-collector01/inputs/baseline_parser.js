(function parsePublisherDeclarations(s,G){
 const lines=[];let off=0;for(const line of s.split("\n")){lines.push({line,start:off});off+=line.length+1;}
 const ds=[];for(let k=0;k<lines.length;k++){const m=/^( *)def ([A-Za-z_]\w*)\(.*\):$/.exec(lines[k].line);if(!m)continue;
  const indent=m[1].length,start=lines[k].start;let n=k+1;
  while(n<lines.length&&(!lines[n].line.trim()||lines[n].line.match(/^ */)[0].length>indent))n++;
  const end=n<lines.length?lines[n].start:s.length,header=lines[k].line,definition=s.slice(start,end);
  ds.push({name:m[2],indent,start_utf16:start,header_end_utf16:start+header.length,end_utf16:end,header,definition,header_pin:G.textPin(header),definition_pin:G.textPin(definition)});
 }return ds;
})