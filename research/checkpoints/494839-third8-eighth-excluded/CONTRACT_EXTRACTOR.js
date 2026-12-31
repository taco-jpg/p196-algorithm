function extractEighthContracts(raw,module,namespace,source,H){
 const matches=[...raw.matchAll(/^(?:(private|protected) )?(def|theorem|instance|abbrev|opaque|axiom|structure|inductive)\b(?:[ \t]+([A-Za-z_][A-Za-z_0-9']*))?/gm)];
 const end=raw.indexOf("#print axioms");let anon=0;
 return matches.map((m,i)=>{
  const stop=i+1<matches.length?matches[i+1].index:end;
  const body=raw.slice(m.index,stop).trimEnd()+"\n",instance=m[2]==="instance"&&!m[3];
  const name=instance?"[anonymous Decidable instance "+(++anon)+"]":m[3];
  const type=body.slice(0,body.indexOf(":=")).trimEnd();
  return {module,name,qualified_name:instance?null:namespace+"."+name,kind:m[2],visibility:m[1]||"public",...(instance?{metadata_label_only:true}:{}),full_type:type,full_declaration:body,source,declaration_identity:{...H.textPin(body),kind:"VIRTUAL_CONTENT_ID_FULL_BODY_EMBEDDED"},source_start_utf16:m.index};
 });
}
