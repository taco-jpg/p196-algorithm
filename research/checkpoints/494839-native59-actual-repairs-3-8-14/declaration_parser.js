function parseSixSource(module,source,raw) {
 const ns=raw.match(/^namespace ([^\n]+)$/m)?.[1]||"";
 const hits=[...raw.matchAll(/^(?:(private|protected|noncomputable) +)?(theorem|lemma|def|abbrev|structure|inductive|opaque) +([^\s:(]+)/gm)];
 return hits.map((m,i)=>{
  let end=i+1<hits.length?hits[i+1].index:raw.length;
  const part=raw.slice(m.index,end),stop=/^(?:#print|end(?: |$)|namespace |section |elab |\/--|\/-!)/m.exec(part.slice(m[0].length));
  if(stop)end=m.index+m[0].length+stop.index;
  const body=raw.slice(m.index,end).trimEnd();
  const eq=body.indexOf(":="),where=body.indexOf(" where"),alt=/\n[ \t]+\|/.exec(body);
  const boundaries=[eq,where,alt?alt.index:-1].filter(x=>x>=0);
  const cut=boundaries.length?Math.min(...boundaries):body.length;
  let header=body.slice(0,cut).trimEnd();
  const {textPin}=eval(load("cut69/hash_helper_raw")+";({textPin})");
  return {module,name:m[3],qualified_name:ns+"."+m[3],kind:m[2],visibility:m[1]||"public",
   full_type:header,full_declaration:body,source,
   declaration_identity:{...textPin(body),kind:"VIRTUAL_CONTENT_ID_FULL_BODY_EMBEDDED"},
   source_start_utf16:m.index};
 });
}
