function extractZeroCut(source,module,namespace,pin,path,H) {
 const matches=[...source.matchAll(/^(private\s+)?(theorem|def)\s+([A-Za-z0-9_]+)\b/gm)],out=[];
 for(let i=0;i<matches.length;i++){
  const m=matches[i],start=m.index,limit=i+1<matches.length?matches[i+1].index:source.length;
  let end=limit;const rest=source.slice(start,limit);
  const stops=[rest.indexOf("\n/--"),rest.indexOf("\n#print"),rest.indexOf("\nend ")].filter(x=>x>=0);
  if(stops.length)end=start+Math.min(...stops);
  const full=source.slice(start,end).trimEnd();
  let at,separator;
  if(m[3]==="incomingProjection"){at=full.indexOf(" where\n");separator=" where\n";}
  else {at=full.indexOf(":= by");separator=":=";}
  if(at<0)throw Error("MISSING_SEPARATOR:"+m[3]);
  const type=full.slice(0,at),body=full.slice(at+separator.length);
  out.push({name:m[3],qualified_name:namespace+"."+m[3],kind:m[2],visibility:m[1]?"private":"public",module,source_file:path,source:pin,
   span:{char_start:start,char_end:start+full.length,byte_start:H.utf8(source.slice(0,start)).length,byte_end:H.utf8(source.slice(0,start+full.length)).length},
   full,type,separator,body,full_pin:H.pin(full),type_pin:H.pin(type),body_pin:H.pin(body)});
 }
 return out;
}