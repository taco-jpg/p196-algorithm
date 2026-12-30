function pythonTopBlocks(text,H) {
  const starts=[...text.matchAll(/^((?:@[^\n]*\n)*)(def|class) ([A-Za-z_][A-Za-z_0-9]*)[(:]/gm)];
  return starts.map((m,i)=>{
    let end=i+1<starts.length?starts[i+1].index:text.length;
    const tail=text.slice(m.index,end);
    for(const marker of ["\nTESTS =","\nif __name__"]){
      const at=tail.indexOf(marker);if(at>=0)end=Math.min(end,m.index+at);
    }
    const full=text.slice(m.index,end).trimEnd()+"\n";
    const lineEnd=full.indexOf("\n",m[1].length);
    const header=full.slice(0,lineEnd),body=full.slice(lineEnd);
    return {name:m[3],kind:m[2],start_byte:H.utf8(text.slice(0,m.index)).length,
      end_byte:H.utf8(text.slice(0,m.index)+full).length,full,header,body,
      full_pin:H.pin(full),header_pin:H.pin(header),body_pin:H.pin(body)};
  });
}
