function extractFourth3(text,module,pin,path,H){
 const ns=text.match(/^namespace (.+)$/m)?.[1];if(!ns)throw Error("NAMESPACE");
 const ms=[...text.matchAll(/^(private\s+)?(theorem|def)\s+([A-Za-z0-9_]+)\b/gm)];
 return ms.map((m,i)=>{
  const start=m.index,limit=i+1<ms.length?ms[i+1].index:text.length,tail=text.slice(start,limit);
  const stops=[tail.indexOf("\n/--"),tail.indexOf("\n#print"),tail.indexOf("\nend ")].filter(x=>x>=0);
  const full=text.slice(start,stops.length?start+Math.min(...stops):limit).trimEnd();
  const equation=m[2]==="def"&&/^def [^\n]+\n  \|/.test(full);
  const byAt=full.indexOf(":= by");
  const at=equation?full.indexOf("\n"):(m[2]==="theorem"?(byAt>=0?byAt:full.lastIndexOf(":=")):full.indexOf(":="));
  if(at<0)throw Error("SEPARATOR_"+m[3]);
  const type=full.slice(0,at),separator=equation?"\n":":=",body=full.slice(at+separator.length);
  return {name:m[3],qualified_name:ns+"."+m[3],kind:m[2],visibility:m[1]?"private":"public",module,source_file:path,source:pin,span:{char_start:start,char_end:start+full.length,byte_start:H.utf8(text.slice(0,start)).length,byte_end:H.utf8(text.slice(0,start+full.length)).length},full,type,separator,body,full_pin:H.pin(full),type_pin:H.pin(type),body_pin:H.pin(body)};
 });
}
