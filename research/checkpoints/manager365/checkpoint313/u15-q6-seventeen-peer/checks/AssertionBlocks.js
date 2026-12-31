function assertionBlocks(s){
 const starts=[...s.matchAll(/^example\b/gm)].map(m=>m.index);
 return starts.map((p,i)=>{
  let b=s.slice(p,starts[i+1]??s.length);
  const e=/\n(?:#print\b|open\b|set_option\b|namespace\b|end\b)/.exec(b);
  if(e)b=b.slice(0,e.index);
  return b.trim();
 });
}