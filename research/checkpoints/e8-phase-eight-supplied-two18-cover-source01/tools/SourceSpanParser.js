function completeLeanDeclarations(source,namespace){
 const G=eval(load("RootGitObjectIntegrityUtilitiesSource"));
 const matches=[...source.matchAll(/^(?:(private|protected) )?(abbrev|def|theorem|macro|structure) (?:"([^"]+)"|([A-Za-z0-9_'.]+))/gm)];
 return matches.map((m,i)=>{
  const start=m.index;let end=i+1<matches.length?matches[i+1].index:source.length;
  const boundary=/^(?:end(?:\s|$)|#print(?:\s|$)|namespace(?:\s|$))/gm;boundary.lastIndex=start+m[0].length;const b=boundary.exec(source);if(b&&b.index<end)end=b.index;
  let body=source.slice(start,end).trimEnd();end=start+body.length;
  let cut=body.indexOf(":=");
  if(m[2]==="macro")cut=body.indexOf("=>");
  if(cut<0)cut=body.indexOf("\n  |");
  if(cut<0&&m[2]==="structure")cut=body.indexOf("where");
  if(cut<0)throw Error("header boundary "+m[0]);
  const header=body.slice(0,cut).trimEnd(),name=m[3]||m[4];
  return{name,kind:m[2],private:m[1]==="private",qualified_name:namespace+"."+name,start_utf16:start,type_end_utf16:start+header.length,end_utf16:end,header,definition:body,header_pin:G.textPin(header),definition_pin:G.textPin(body)};
 });
}
