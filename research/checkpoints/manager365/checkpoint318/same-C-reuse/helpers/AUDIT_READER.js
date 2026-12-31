function audits(s,P){
 const out=[],qs=[...s.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(m=>m[1]);
 for(const m of s.matchAll(/^example\b/gm)){
  const rest=s.slice(m.index+7);
  const end=/^(?:example\b|#print\b|#check\b|open\b|set_option\b|namespace\b|section\b|end\b|import\b)/m.exec(rest);
  const block=rest.slice(0,end?end.index:rest.length).trim();
  const marks=[...block.matchAll(/:=\s*by\b/g)], mark=marks[marks.length-1];
  if(!mark)throw Error("Missing final proof boundary at "+m.index);
  const header=block.slice(0,mark.index).trim(), colon=P.top(header,":");
  const binders=header.slice(0,colon).trim(),prefix=s.slice(0,m.index);
  const opens=[...prefix.matchAll(/^open\s+(.+)$/gm)].flatMap(x=>x[1].trim().split(/\s+/));
  out.push({offset:m.index,block,binders,args:P.args(binders),type:header.slice(colon+1).trim(),
     proof:block.slice(mark.index+mark[0].length).trim(),query:qs[out.length],opens});
 }
 return out;
}