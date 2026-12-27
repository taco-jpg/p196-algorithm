function declarations(src){
 const starts=[...src.matchAll(/^(private\s+)?(theorem|lemma|def|abbrev|structure)\s+([^\s(:]+)/gm)];
 return starts.map((m,i)=>{
  const end=starts[i+1]?.index??src.length,whole=src.slice(m.index,end),k=whole.indexOf(":=");
  if(k<0)throw new Error("No declaration assignment:"+m[3]);
  return {name:m[3],kind:m[2],private:!!m[1],offset:m.index,line:src.slice(0,m.index).split("\n").length,
   header:whole.slice(0,k),body:whole.slice(k),whole};
 });
}
