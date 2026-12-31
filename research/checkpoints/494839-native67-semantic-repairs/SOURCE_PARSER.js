
function extractSimpleLeanModule(raw,module,source,P){
 const ns=(raw.match(/^namespace\s+([A-Za-z0-9_.]+)/m)||[])[1];
 if(!ns)throw new Error("namespace missing: "+module);
 const matches=[...raw.matchAll(/^(?:(private|protected|noncomputable)\s+)?(theorem|def|abbrev|structure|instance)\s+([A-Za-z0-9_']+)/gm)];
 const records=matches.map((m,i)=>{
  let end=i+1<matches.length?matches[i+1].index:raw.length;
  const tail=raw.slice(m.index,end);const stop=tail.search(/^#print axioms|^end\s/m);if(stop>=0)end=m.index+stop;
  const before=raw.slice(m.index,end);const doc=before.search(/\n\/--[\s\S]*?-\s*\/\s*$/);if(doc>=0)end=m.index+doc;
  const full=raw.slice(m.index,end).trimEnd()+"\n";
  const theoremProof=m[2]==="theorem"?full.indexOf(":= by"):-1;
  const equation=full.search(/\n[ \t]*\|/);
  const assignment=full.indexOf(":=");
  const delim=m[2]==="structure"?full.indexOf(" where"):(m[2]==="theorem"?(theoremProof>=0?theoremProof:full.lastIndexOf(":=")):(equation>=0&&(assignment<0||equation<assignment)?equation:assignment));
  if(delim<0)throw new Error("declaration delimiter missing: "+m[3]);
  const fullType=full.slice(0,delim).trimEnd();
  return {module,name:m[3],qualified_name:ns+"."+m[3],kind:m[2],visibility:m[1]||"public",full_type:fullType,full_declaration:full,source,declaration_identity:{...P.textPin(full),kind:"VIRTUAL_CONTENT_ID_FULL_BODY_EMBEDDED"},source_start_utf16:m.index};
 });
 return {namespace:ns,imports:[...raw.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]),options:[...raw.matchAll(/^set_option\s+.*$/gm)].map(m=>m[0]),audits:[...raw.matchAll(/^#print axioms\s+(\S+)/gm)].map(m=>({name:m[1],qualified_name:m[1].startsWith(ns+".")?m[1]:ns+"."+m[1],command:m[0]})),declarations:records,qualification:"Text inventory extractor for the verified single-namespace source45 closure. Theorem types retain type-level let assignments through the actual := by proof delimiter; term definitions use their first assignment. Equation-style definitions stop at the first equation; the eight inspected non-by term proofs use their final assignment. Named instance declarations are included explicitly; unnamed instances remain in their exact full-source context. Not a Lean parser or elaborator."};
}
