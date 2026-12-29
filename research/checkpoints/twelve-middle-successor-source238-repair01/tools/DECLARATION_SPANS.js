function declarations(raw){
 const starts=[...raw.matchAll(/^(private )?(theorem|def) ([A-Za-z0-9_']+)/gm)];
 return starts.map((m,i)=>{
  let end=i+1<starts.length?starts[i+1].index:raw.indexOf("\n#check ",m.index);
  if(end<0)end=raw.indexOf("\nend ",m.index);
  const segment=raw.slice(m.index,end),split=segment.indexOf(":=");
  if(split<0)throw Error("header "+m[3]);
  return{name:m[3],kind:m[2],private:!!m[1],start:m.index,end,header:segment.slice(0,split+2),body:segment.slice(split+2),whole:segment};
 });
}
