function fixtureBlocks(text) {
  const matches=[...text.matchAll(/^(?:    )?def ([A-Za-z_]\w*)\(/gm)];
  return matches.map((m,i)=>{
    const start=m.index;
    let end=i+1<matches.length?matches[i+1].index:text.length;
    if(m[1]==="main"){const guard=text.indexOf("\nif __name__",start);if(guard>=0&&guard<end)end=guard+1;}
    const full=text.slice(start,end),cut=full.indexOf(":\n")+2;
    if(cut<2)throw Error("Missing signature terminator "+m[1]);
    return {name:m[1],key:m[1].startsWith("test_")?m[1].slice(0,7):m[1],
      start,end,full,signature:full.slice(0,cut),body:full.slice(cut)};
  });
}
