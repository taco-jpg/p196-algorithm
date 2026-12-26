function pythonRegions(text){
 const lines=text.match(/[^\n]*\n|[^\n]+$/g)||[],starts=[];let p=0;
 for(let i=0;i<lines.length;i++){const line=lines[i],m=/^( *)(def|class) ([A-Za-z_]\w*)\b/.exec(line);if(m)starts.push({line:i,offset:p,indent:m[1].length,kind:m[2],short:m[3]});p+=line.length;}
 const offsets=[];p=0;for(const line of lines){offsets.push(p);p+=line.length;}offsets.push(p);
 return starts.map(x=>{
 let end=x.line+1;
 while(end<lines.length){const line=lines[end];if(line.trim()!==""&&!/^\s*#/.test(line)){const ind=/^ */.exec(line)[0].length;if(ind<=x.indent)break;}end++;}
 const parents=starts.filter(y=>y.line<x.line&&y.indent<x.indent).filter(y=>{for(let i=y.line+1;i<x.line;i++){if(lines[i].trim()&&!/^\s*#/.test(lines[i])&&/^ */.exec(lines[i])[0].length<=y.indent)return false;}return true;});
 return {name:[...parents.map(y=>y.short),x.short].join("."),kind:x.kind,body:text.slice(x.offset,offsets[end]),line:x.line+1};
 });
}

