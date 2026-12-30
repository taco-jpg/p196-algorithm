function declarationRecords(file,module,namespace,H) {
  const text=file.text,re=/^(?:(private)\s+)?(def|abbrev|theorem|structure|inductive)\s+([^\s(:]+)/gm;
  const starts=[...text.matchAll(re)],out=[];
  for(const m of starts) {
    const start=m.index,tail=text.slice(start);
    const boundary=/\n(?=\/--|\/-|#print|end(?:\s|$)|(?:private\s+)?(?:def|abbrev|theorem|structure|inductive)\s)/g;
    boundary.lastIndex=m[0].length;
    const endMatch=boundary.exec(tail),full=(endMatch?tail.slice(0,endMatch.index):tail).trimEnd();
    let cut=full.indexOf(":="),separator,body,type;
    if(cut>=0){type=full.slice(0,cut);separator=":=";body=full.slice(cut+2);}
    else if((cut=full.indexOf(" where\n"))>=0){type=full.slice(0,cut);separator=" where\n";body=full.slice(cut+7);}
    else if((cut=full.indexOf("\n  |"))>=0){type=full.slice(0,cut);separator="\n";body=full.slice(cut+1);}
    else throw Error("declaration separator "+m[3]);
    if(type+separator+body!==full)throw Error("declaration reconstruction "+m[3]);
    const start_byte=H.utf8(text.slice(0,start)).length;
    out.push({name:m[3],kind:m[2],private:!!m[1],module,namespace,
      qualified_name:namespace+"."+m[3],source:file.pin,source_file:file.path,
      start_byte,end_byte:start_byte+H.utf8(full).length,full,type,separator,body,
      full_pin:H.pin(full),type_pin:H.pin(type),body_pin:H.pin(body)});
  }
  return out;
}
