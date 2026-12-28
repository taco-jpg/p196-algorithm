function extractDual(source,module,namespace,pin,path,H) {
 const matches=[...source.matchAll(/^(private\s+)?(theorem|def)\s+([A-Za-z0-9_]+)\b/gm)];
 return matches.map((m,i)=>{
  const start=m.index,limit=i+1<matches.length?matches[i+1].index:source.length,rest=source.slice(start,limit);
  const stops=[rest.indexOf("\n/--"),rest.indexOf("\n#print"),rest.indexOf("\nend ")].filter(x=>x>=0);
  const full=source.slice(start,stops.length?start+Math.min(...stops):limit).trimEnd();
  const at=full.indexOf(":=");if(at<0)throw Error("Missing declaration separator: "+m[3]);
  const type=full.slice(0,at),separator=":=",body=full.slice(at+2);
  return {name:m[3],qualified_name:namespace+"."+m[3],kind:m[2],visibility:m[1]?"private":"public",
   module,source_file:path,source:pin,span:{char_start:start,char_end:start+full.length,
   byte_start:H.utf8(source.slice(0,start)).length,byte_end:H.utf8(source.slice(0,start+full.length)).length},
   full,type,separator,body,full_pin:H.pin(full),type_pin:H.pin(type),body_pin:H.pin(body)};
 });
}
