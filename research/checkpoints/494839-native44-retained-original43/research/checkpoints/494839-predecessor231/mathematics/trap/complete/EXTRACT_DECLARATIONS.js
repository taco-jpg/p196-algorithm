function declarations(s,H){
 const text=s.source_text, starts=[...text.matchAll(/^(?:(private) )?(def|theorem) ([A-Za-z_][A-Za-z0-9_']*)\b/gm)];
 return starts.map(m=>{
  const from=m.index;let end=text.length;
  const rest=text.slice(from+m[0].length),stop=rest.search(/^(?:(?:private )?(?:def|theorem)\b|\/--|#print axioms|end W20ScalarT240)/m);
  if(stop>=0)end=from+m[0].length+stop;
  const full=text.slice(from,end).trimEnd();end=from+full.length;
  const p=m[2]==="theorem"?full.indexOf(" := by"):full.indexOf(" :=");
  if(p<0)throw Error("declaration separator "+m[3]);
  const type=full.slice(0,p),separator=" :=",body=full.slice(p+separator.length);
  return{name:m[3],qualified_name:s.namespace+"."+m[3],kind:m[2],visibility:m[1]?"private":"public",module:s.module,source_file:s.path,source:s.pin,span:{char_start:from,char_end:end,byte_start:H.utf8(text.slice(0,from)).length,byte_end:H.utf8(text.slice(0,end)).length},full,type,separator,body,full_pin:H.pin(full),type_pin:H.pin(type),body_pin:H.pin(body)};
 });
}
