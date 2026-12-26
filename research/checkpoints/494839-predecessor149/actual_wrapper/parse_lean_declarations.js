function parseLeanDeclarations(text){
 const hits=[...text.matchAll(/^(?:(private) )?(def|theorem|structure|inductive|abbrev)\s+([A-Za-z0-9_.]+)/gm)];
 return hits.map((m,i)=>{
  let end=i+1<hits.length?hits[i+1].index:text.length;
  for(const re of [/^#print axioms /m,/^end /m]){const a=text.slice(m.index,end).search(re);if(a>=0)end=Math.min(end,m.index+a);}
  let full=text.slice(m.index,end).trimEnd();
  const doc=full.lastIndexOf("\n/--");
  if(doc>=0&&full.slice(doc).trimEnd().endsWith("-/")) full=full.slice(0,doc).trimEnd();
  let cut=-1;
  if(m[2]==="theorem")cut=full.indexOf(" := by");
  else if(["def","abbrev"].includes(m[2]))cut=full.indexOf(" :=");
  else cut=full.indexOf(" where");
  if(cut<0&&m[2]==="theorem")cut=full.indexOf(" :=");
  return{name:m[3],kind:m[2],private:!!m[1],full,type:cut<0?full:full.slice(0,cut),body:cut<0?"":full.slice(cut),start:m.index};
 });
}