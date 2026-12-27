function extractTheorems(textValue,module,namespace,pin,path,H){
 const re=/^(private\s+)?(theorem|def)\s+([A-Za-z0-9_]+)\b/gm;
 const matches=[...textValue.matchAll(re)], records=[];
 for(let i=0;i<matches.length;i++){
  const m=matches[i],start=m.index;
  let end=i+1<matches.length?matches[i+1].index:textValue.length;
  const tail=textValue.slice(start,end);
  const stops=[tail.indexOf("\n/--"),tail.indexOf("\n#print"),tail.indexOf("\nend ")].filter(x=>x>=0);
  if(stops.length)end=start+Math.min(...stops);
  const full=textValue.slice(start,end).trimEnd();
  let split=m[2]==="theorem"?full.indexOf(":= by"):-1;
  if(split<0)split=full.lastIndexOf(":=");
  if(split<0)throw Error("NO_PROOF_SEPARATOR:"+m[3]);
  const type=full.slice(0,split),separator=":=",body=full.slice(split+2);
  records.push({
   name:m[3],qualified_name:namespace+"."+m[3],kind:m[2],
   visibility:m[1]?"private":"public",source_file:path,module,source:pin,
   span:{start_byte:H.utf8(textValue.slice(0,start)).length,end_byte:H.utf8(textValue.slice(0,start+full.length)).length},
   full,type,separator,body,full_pin:H.pin(full),type_pin:H.pin(type),body_pin:H.pin(body)
  });
 }
 return records;
}