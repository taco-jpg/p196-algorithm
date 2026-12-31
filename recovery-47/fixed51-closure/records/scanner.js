return function(H,raw,paths){
 const lines=raw.split(/\r?\n/), imports=[], declarations=[], namespaces=[], text_features=[];
 for(let i=0;i<lines.length;i++){
  const s=lines[i],m=s.match(/^\s*(?:public\s+)?import\s+(.+?)\s*$/);
  if(m)imports.push({line:i+1,literal:s,names:m[1].split(/\s+/).filter(Boolean)});
  const n=s.match(/^\s*(namespace|end)\s+(\S+)/);if(n)namespaces.push({line:i+1,kind:n[1],name:n[2]});
  const d=s.match(/^\s*(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*(theorem|lemma|def|abbrev|structure|class|inductive|instance|axiom|constant)\s+([^\s(:{]+)/);
  if(d)declarations.push({line:i+1,kind:d[1],name:d[2],literal:s});
  if(/\b(sorry|admit|axiom|FAILED|REJECTED|UNINVOKED|NOT_RUN|UNCOMPILED|ACCEPTED|COMPILE_REPLAY_AUDIT_PASS)\b/.test(s))
    text_features.push({line:i+1,literal:s});
 }
 let json_payload=false;try{const x=JSON.parse(raw);json_payload=x!==null&&typeof x==="object";}catch{}
 const han=[...raw.matchAll(/[\u3400-\u4dbf\u4e00-\u9fff\uf900-\ufaff]/g)].length;
 return{identity:H.pin(raw),original_paths:paths,line_count:lines.length,ends_with_newline:raw.endsWith("\n"),han_count:han,json_payload,imports,namespaces,declarations,text_features,qualification:"Whole bytes authenticated. Imports, declarations, names and status tokens are lexical features only; no parsing, compilation, theorem proof, axiom audit or official object replay is performed."};
};