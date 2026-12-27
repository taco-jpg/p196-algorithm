function declared(text,name){
  const escaped=name.replace(/[.*+?^${}()|[\]\\]/g,"\\$&");
  const re=new RegExp("^(?:(?:private|protected|noncomputable)\\s+)?(?:def|abbrev|theorem|lemma|inductive|structure)\\s+"+escaped+"(?=\\s|\\()","m");
  const m=re.exec(text);if(!m)throw Error("declaration absent: "+name);
  const next=/^(?:def |abbrev |theorem |lemma |inductive |structure |private |protected |noncomputable |#print|end(?:\s|$)|\/--|set_option |open |namespace |import )/gm;
  next.lastIndex=m.index+1;const n=next.exec(text);
  const full=text.slice(m.index,n?n.index:text.length).trimEnd();
  let p=full.indexOf(":="),type,separator,body;
  if(p>=0){type=full.slice(0,p).trimEnd();separator=full.slice(type.length,p+2);body=full.slice(p+2);}
  else if(full.includes("\n  |")){p=full.indexOf("\n  |");type=full.slice(0,p);separator="\n";body=full.slice(p+1);}
  else if(full.includes(" where\n")){p=full.indexOf(" where\n");type=full.slice(0,p);separator=" where\n";body=full.slice(p+7);}
  else throw Error("unsupported declaration separator: "+name);
  return {name,full,type,separator,body,char_start:m.index,char_end:m.index+full.length};
}
function makeRecord(doc,name,qualified,role,H){
  const r=declared(doc.text,name);
  return {...r,qualified_name:qualified,role,module:doc.module,source_file:doc.path,source:doc.pin,
    byte_start:H.utf8(doc.text.slice(0,r.char_start)).length,
    byte_end:H.utf8(doc.text.slice(0,r.char_end)).length,
    full_pin:H.pin(r.full),type_pin:H.pin(r.type),body_pin:H.pin(r.body)};
}
