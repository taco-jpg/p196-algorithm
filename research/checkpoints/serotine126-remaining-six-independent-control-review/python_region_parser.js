function pythonRegions(body){
 const lines=body.match(/[^\n]*\n|[^\n]+$/g)||[],offsets=[];let n=0;for(const line of lines){offsets.push(n);n+=line.length;}
 const declarations=[];
 for(let i=0;i<lines.length;i++){
  const m=/^(\s*)(def|class) ([A-Za-z_]\w*)\b/.exec(lines[i]);if(!m)continue;
  declarations.push({line:i,indent:m[1].length,kind:m[2],short:m[3]});
 }
 return declarations.map((d,idx)=>{
  let endLine=lines.length;
  for(let i=d.line+1;i<lines.length;i++){
   if(!lines[i].trim())continue;
   const indent=/^ */.exec(lines[i])[0].length;
   if(indent<=d.indent){endLine=i;break;}
  }
  let raw=body.slice(offsets[d.line],endLine<lines.length?offsets[endLine]:body.length);
  const parents=declarations.slice(0,idx).filter(p=>p.indent<d.indent&&p.line<d.line).filter((p,j,a)=>!a.slice(j+1).some(q=>q.indent<=p.indent));
  return{name:parents.map(x=>x.short).concat(d.short).join("."),kind:d.kind,body:raw,start:offsets[d.line]};
 });
}


