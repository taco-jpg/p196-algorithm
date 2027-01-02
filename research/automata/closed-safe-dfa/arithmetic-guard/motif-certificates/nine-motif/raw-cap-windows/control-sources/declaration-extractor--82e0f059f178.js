function extractDeclaration(raw,source,module,namespace,name,usage){
 const re=new RegExp("^(?:(?:private|protected|noncomputable) )?(theorem|def|abbrev|structure|inductive) "+name.replace(/[.*+?^$()|[\]\\]/g,"\\$&")+"(?=[\\s:(])","m");
 const m=re.exec(raw);if(!m)throw Error("missing declaration "+module+"."+name);
 const start=m.index,rest=raw.slice(start+m[0].length);
 const next=/^(?:(?:private|protected|noncomputable) )?(?:theorem|def|abbrev|structure|inductive) |^instance |^namespace |^end(?: |$)|^#print axioms |^set_option /m.exec(rest);
 let end=next?start+m[0].length+next.index:raw.length;
 const doc=raw.lastIndexOf("\n/--",end);if(doc>=start&&/^\/--[\s\S]*-\/\s*$/.test(raw.slice(doc+1,end)))end=doc;
 const full=raw.slice(start,end).trimEnd();end=start+full.length;
 let headerEnd;
 if(m[1]==="structure"){headerEnd=full.indexOf(" where");if(headerEnd<0)headerEnd=full.indexOf("\n");}
 else if(m[1]==="inductive")headerEnd=full.indexOf("\n  |");
 else {headerEnd=full.indexOf(" :=");const eqn=full.indexOf("\n  |");if(eqn>=0&&(headerEnd<0||eqn<headerEnd))headerEnd=eqn;}
 if(headerEnd<0)throw Error("missing header boundary "+name);
 const header=full.slice(0,headerEnd).trimEnd();
 return {module,namespace,name,qualified_name:namespace+"."+name,kind:m[1],private:/^private /.test(full),visibility:/^private /.test(full)?"private_literal_donor_or_local":"public",source,source_start_utf16:start,source_end_utf16:end,source_start_byte:H.utf8(raw.slice(0,start)).length,source_end_byte:H.utf8(raw.slice(0,end)).length,full_header:header,full_declaration:full,header_identity:H.textPin(header),declaration_identity:H.textPin(full),usage};
}