function parseLowSource(raw,ns,H) {
 const starts=[...raw.matchAll(/^(private\s+)?(theorem|def)\s+([A-Za-z0-9_]+)\b/gm)];
 return starts.map((m,i)=>{
  let end=i+1<starts.length?starts[i+1].index:raw.length;
  for(const marker of ["\n#print axioms ","\nend "+ns]){const k=raw.indexOf(marker,m.index);if(k>=0&&k<end)end=k;}
  const text=raw.slice(m.index,end).trimEnd(), pos=text.indexOf(":=");
  if(pos<0)throw new Error("missing explicit declaration boundary "+m[3]);
  const header=text.slice(0,pos).trimEnd(),body=text.slice(pos);
  return {name:m[3],qualified_name:ns+"."+m[3],visibility:m[1]?"private":"public",kind:m[2],start_utf16:m.index,end_utf16:m.index+text.length,text,header,body,span_identity:H(text),header_identity:H(header),body_identity:H(body)};
 });
}
