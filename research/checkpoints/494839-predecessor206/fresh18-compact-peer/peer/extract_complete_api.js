function extractCompactDeclaration(file,module,namespace,name,H){
 const re=new RegExp("^(?:private )?(?:theorem|def|abbrev) "+name+"\\b","m"),m=re.exec(file.text);if(!m)throw Error("Missing "+name);
 const start=m.index,tail=file.text.slice(start),next=/\n(?:private )?(?:theorem|def|abbrev) [A-Za-z0-9_]+/.exec(tail.slice(1));let end=next?start+1+next.index+1:file.text.length;
 const print=file.text.indexOf("\n#print axioms",start);if(print>=0&&print<end)end=print;const close=file.text.indexOf("\nend ",start);if(close>=0&&close<end)end=close;const doc=file.text.lastIndexOf("\n/--",end-1);if(doc>start)end=doc;
 const full=file.text.slice(start,end).trimEnd();let at=full.indexOf(" :="),separator,body,type;
 if(at>=0){separator=/^ :=\s*/.exec(full.slice(at))[0];type=full.slice(0,at);body=full.slice(at+separator.length);}else{at=full.indexOf("\n  |");if(at<0)throw Error("No exact split "+name);type=full.slice(0,at);separator="\n";body=full.slice(at+1);}
 return{module,namespace,name:namespace+"."+name,source:file.pin,start_utf8:H.utf8(file.text.slice(0,start)).length,end_utf8:H.utf8(file.text.slice(0,start+full.length)).length,full,type,separator,body,full_pin:H.pin(full),type_pin:H.pin(type),body_pin:H.pin(body)};
}
