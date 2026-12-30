function extractBridgeDeclaration(source,module,name,H) {
 const escaped=name.replace(/[.*+?^${}()|[\]\\]/g,"\\$&");
 const re=new RegExp("^(private )?(theorem|def|abbrev|structure) "+escaped+"\\b","m");
 const m=re.exec(source.text);if(!m)throw Error("missing declaration "+name);
 const start=m.index,tail=source.text.slice(start+m[0].length);
 const next=/\n(?:(?:private )?(?:theorem|def|abbrev|structure) |\/--|\/-!|#print |end )/.exec(tail);
 const provisional=next?start+m[0].length+next.index:source.text.length;
 const full=source.text.slice(start,provisional).trimEnd();
 const end=start+full.length,at=full.indexOf(":=");
 if(at<0)throw Error("missing separator "+name);
 const type=full.slice(0,at),separator=":=",body=full.slice(at+2);
 const namespace=module==="P196.W20ScalarT240.PrefixTransport"||module==="P196.W20ScalarT240.PrefixPhysical"||module==="P196.W20ScalarT240.ExceptionalPrefix"?"W20ScalarT240.ExceptionalPrefix":module==="P196.W20ScalarT240.LatePrefixBoundary"?"W20ScalarT240.LatePrefixBoundary":"W20ScalarT240";
 return{name,qualified_name:namespace+"."+name,kind:m[2],visibility:m[1]?"private":"public",module,source_file:"source/"+module.replaceAll(".","/")+".lean.txt",source:source.pin,span:{char_start:start,char_end:end,byte_start:H.utf8(source.text.slice(0,start)).length,byte_end:H.utf8(source.text.slice(0,end)).length},full,type,separator,body,full_pin:H.pin(full),type_pin:H.pin(type),body_pin:H.pin(body)};
}