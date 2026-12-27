function selectedLeanDeclaration(doc, name, namespace, pin, utf8) {
  if (!/^[A-Za-z0-9_]+$/.test(name)) throw new Error("fixed declaration name");
  const rx = new RegExp("^(private )?(def|theorem|abbrev|structure|inductive) " + name + "(?=[\\s(:])", "m");
  const match = rx.exec(doc.text);
  if (!match) throw new Error("missing declaration " + name);
  const start = match.index;
  const rest = doc.text.slice(start + match[0].length);
  const next = rest.search(/^(?:private )?(?:def|theorem|abbrev|structure|inductive) |^namespace |^end |^#print axioms /m);
  const end = next < 0 ? doc.text.length : start + match[0].length + next;
  let tail = doc.text.slice(start,end).trimEnd();
  while (tail.endsWith("-/")) {
    const p=tail.lastIndexOf("/--");
    if (p<0) break;
    tail=tail.slice(0,p).trimEnd();
  }
  const full=tail+"\n";
  if (doc.text.slice(start,start+full.length)!==full) throw new Error("interval mismatch "+name);
  let split=full.indexOf(":="), separator=":=";
  if (match[2]==="structure" || match[2]==="inductive") {
    const w=/\bwhere\b/.exec(full);
    if(!w)throw new Error("missing where");
    split=w.index;separator="where";
  }
  if(split<0)throw new Error("missing separator "+name);
  const type=full.slice(0,split),body=full.slice(split+separator.length);
  return {name,kind:match[2],private:!!match[1],namespace,
    qualified_name:namespace+"."+name,module:doc.module,source_file:doc.path,
    source:doc.pin,start_byte:utf8(doc.text.slice(0,start)).length,
    end_byte:utf8(doc.text.slice(0,start+full.length)).length,
    full,type,separator,body,full_pin:pin(full),type_pin:pin(type),body_pin:pin(body)};
}
