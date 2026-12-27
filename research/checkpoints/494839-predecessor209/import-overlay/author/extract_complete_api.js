function extractSimpleLeanDeclarations(doc,pin,utf8) {
  const text=doc.text, ns=/^namespace ([^\n]+)$/m.exec(text)?.[1];
  if(!ns)throw Error("single namespace required");
  const ms=[...text.matchAll(/^(def|theorem|abbrev) ([^\s(:]+)/gm)];
  const records=[];
  for(let i=0;i<ms.length;i++){
    const m=ms[i],start=m.index;
    let end=i+1<ms.length?ms[i+1].index:text.length;
    const nextCommand=text.slice(start,end).search(/^#print axioms |^end /m);
    if(nextCommand>=0)end=start+nextCommand;
    let tail=text.slice(start,end).trimEnd();
    while(tail.endsWith("-/")) {
      const p=tail.lastIndexOf("/--");if(p<0)break;
      const before=tail.slice(0,p);if(!before.includes(":="))break;
      tail=before.trimEnd();
    }
    const full=tail+"\n",sep=full.indexOf(":=");
    if(sep<0||text.slice(start,start+full.length)!==full)throw Error("declaration boundary "+m[2]);
    const type=full.slice(0,sep),separator=":=",body=full.slice(sep+2);
    records.push({name:m[2],kind:m[1],namespace:ns,qualified_name:ns+"."+m[2],module:doc.module,source_file:doc.path,source:doc.pin,start_byte:utf8(text.slice(0,start)).length,end_byte:utf8(text.slice(0,start+full.length)).length,full,type,separator,body,full_pin:pin(full),type_pin:pin(type),body_pin:pin(body)});
  }
  return records;
}