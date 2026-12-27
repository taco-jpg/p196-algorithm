function terminal73Declarations(file,H){
 const text=file.text,ms=[...text.matchAll(/^(private\s+)?(def|theorem)\s+([A-Za-z_][A-Za-z0-9_']*)/gm)];
 return ms.map((m,i)=>{
  let end=i+1<ms.length?ms[i+1].index:text.length;
  const seg=text.slice(m.index,end),stops=[seg.indexOf("\n#print"),seg.indexOf("\nend "),seg.indexOf("\n/--")].filter(x=>x>=0);
  if(stops.length)end=m.index+Math.min(...stops);
  const full=text.slice(m.index,end).trimEnd(),split=full.indexOf(":=");
  if(split<0)throw Error("DECLARATION_SEPARATOR:"+m[3]);
  const type=full.slice(0,split),separator=":=",body=full.slice(split+2);
  return{name:m[3],qualified_name:"W20ScalarT240.Terminal73ThreeCell."+m[3],kind:m[2],visibility:m[1]?"private":"public",module:file.module,source:file.pin,source_file:file.path,span:{start_byte:H.utf8(text.slice(0,m.index)).length,end_byte:H.utf8(text.slice(0,m.index+full.length)).length},full,type,separator,body,full_pin:H.pin(full),type_pin:H.pin(type),body_pin:H.pin(body)};
 });
}
