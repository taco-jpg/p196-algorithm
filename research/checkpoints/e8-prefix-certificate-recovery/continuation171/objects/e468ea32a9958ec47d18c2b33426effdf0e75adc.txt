(function ExtractPreparationDeclarations(text,G){
 const all=[...text.matchAll(/^def ([A-Za-z_][A-Za-z0-9_]*)\([^\n]*\):[ \t]*$/gm)],tail=text.indexOf('\nif __name__',all.at(-1)?.index||0);
 return all.map((m,i)=>{
  const start=m.index,end=i+1<all.length?all[i+1].index:tail<0?text.length:tail+1,header=m[0].trimEnd(),body=text.slice(start,end);
  return{name:m[1],indent:0,start_utf16:start,header_start_utf16:start,header_end_utf16:start+header.length,end_utf16:end,header,text:body,header_pin:G.textPin(header),pin:G.textPin(body)};
 });
})