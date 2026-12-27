function spatialDeclarations(file,H,namespace) {
 const s=file.text;
 const rx=/^(?:@\[[^\n]*\]\s*)?(private\s+)?(def|theorem|structure|instance|abbrev)\s*(?:([A-Za-z_][A-Za-z0-9_']*))?/gm;
 const ms=[...s.matchAll(rx)];
 return ms.map((m,i)=>{
  let e=i+1<ms.length?ms[i+1].index:s.length;
  const seg=s.slice(m.index,e),stops=["\n#print","\nend ","\n/--","\n/-!"].map(x=>seg.indexOf(x)).filter(x=>x>=0);
  if(stops.length)e=m.index+Math.min(...stops);
  const full=s.slice(m.index,e).trimEnd();let p=-1,separator=":=";
  if(m[2]==="structure"){p=full.indexOf("where");separator="where";}
  else {
   p=(m[2]==="theorem"||m[2]==="instance")?full.indexOf(":= by"):full.indexOf(":=");
   if(p<0)p=full.indexOf(":=");
   const eq=full.indexOf("\n  |");if(eq>=0&&(p<0||eq<p)){p=eq;separator="\n";}
  }
  if(p<0)throw Error("SEPARATOR:"+m[2]+":"+m[3]);
  const type=full.slice(0,p),body=full.slice(p+separator.length),start=H.utf8(s.slice(0,m.index)).length;
  const anonymous=m[2]==="instance"&&!m[3],name=anonymous?"anonymous_instance_at_"+start:m[3];
  return {name,qualified_name:anonymous?null:namespace+"."+name,kind:m[2],visibility:m[1]?"private":"public",anonymous,source_file:file.path,module:file.module,source:file.pin,span:{start_byte:start,end_byte:start+H.utf8(full).length},full,type,separator,body,full_pin:H.pin(full),type_pin:H.pin(type),body_pin:H.pin(body)};
 });
}