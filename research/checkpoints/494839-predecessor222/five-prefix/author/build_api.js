function buildFullDeclaration(text,name,namespace,source,path,H){
 const escaped=name.replace(/[.*+?^${}()|[\]\\]/g,"\\$&");
 const re=new RegExp("^(?:@\\[[^\\n]*\\]\\s*)?(?:private\\s+)?(?:def|theorem|abbrev)\\s+"+escaped+"\\b","m");
 const m=text.match(re);if(!m)throw Error("declaration not found "+name);
 const start=m.index,next=text.indexOf("\n\n",start),full=text.slice(start,next<0?text.length:next).trimEnd();
 let type,separator,body,split=full.indexOf(":=");
 if(split>=0){type=full.slice(0,split).trimEnd();let end=split+2;while(/\s/.test(full[end]??"")&&end<full.length)end++;separator=full.slice(type.length,end);body=full.slice(end);}
 else{split=full.indexOf("\n  |");if(split<0)throw Error("unsupported equation declaration "+name);type=full.slice(0,split);separator="\n";body=full.slice(split+1);}
 if(type+separator+body!==full)throw Error("split identity "+name);
 return {name,qualified_name:namespace?namespace+"."+name:name,source_file:path,source,span:{start_byte:H.utf8(text.slice(0,start)).length,end_byte:H.utf8(text.slice(0,start+full.length)).length},full,type,separator,body,full_pin:H.pin(full),type_pin:H.pin(type),body_pin:H.pin(body)};
}
