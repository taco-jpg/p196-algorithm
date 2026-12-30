function cycleMassDeclarations(file,H,namespace) {
 const s=file.text,ms=[...s.matchAll(/^(private\s+)?(def|theorem)\s+([A-Za-z_][A-Za-z0-9_']*)/gm)];
 return ms.map((m,i)=>{
  let e=i+1<ms.length?ms[i+1].index:s.length;
  const segment=s.slice(m.index,e),stop=[segment.indexOf("\n#print"),segment.indexOf("\nend "),segment.indexOf("\n/--"),segment.indexOf("\n/-!")].filter(x=>x>=0);
  if(stop.length)e=m.index+Math.min(...stop);
  const full=s.slice(m.index,e).trimEnd();let p=m[2]==="theorem" ? full.indexOf(":= by") : full.indexOf(":="),sep=":=";
  if(p<0)p=full.indexOf(":=");
  const eq=full.indexOf("\n  |");if(eq>=0&&(p<0||eq<p)){p=eq;sep="\n";}
  if(p<0)throw Error("SEPARATOR:"+m[3]);
  const type=full.slice(0,p),body=full.slice(p+sep.length);
  return{name:m[3],qualified_name:namespace+"."+m[3],kind:m[2],visibility:m[1]?"private":"public",module:file.module,source_file:file.path,source:file.pin,span:{start_byte:H.utf8(s.slice(0,m.index)).length,end_byte:H.utf8(s.slice(0,m.index+full.length)).length},full,type,separator:sep,body,full_pin:H.pin(full),type_pin:H.pin(type),body_pin:H.pin(body)};
 });
}

