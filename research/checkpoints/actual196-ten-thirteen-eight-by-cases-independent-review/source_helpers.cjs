function declarations(body){
 const m=[...body.matchAll(/^(private )?(theorem|def|abbrev) ([A-Za-z0-9_]+)/gm)];
 return m.map((x,i)=>{let s=body.slice(x.index,i+1<m.length?m[i+1].index:body.length);
 s=s.split(/\n(?:\/--|\/-!|end |#print )/)[0].trimEnd();
 return {name:x[3],private:!!x[1],kind:x[2],text:s};});
}
function extract(body,audit,moduleName){
 const out={endpoints:[],full_public_types:{},full_expanded_types:{},raw_public_types:{},raw_expanded_types:{},argument_order:{},explicit_argument_counts:{},calls:{}};
 const publicMatches=[...body.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)];
 const examples=[...audit.matchAll(/^example\b/gm)];
 if(publicMatches.length!==examples.length)throw Error("Public/example count mismatch");
 publicMatches.forEach((m,i)=>{
  const name=moduleName+"."+m[1],raw=body.slice(m.index+m[0].length,body.indexOf(":=",m.index));
  const em=examples[i],eraw=audit.slice(em.index+em[0].length,audit.indexOf(":=",em.index));
  const eb=audit.slice(audit.indexOf(":=",em.index),i+1<examples.length?examples[i+1].index:audit.indexOf("#print",em.index));
  const call=eb.match(/\bexact\s+([A-Za-z0-9_.]+)\s+([^\n]+)/);
  const args=[...raw.matchAll(/\(([A-Za-z0-9_ ]+)\s*:/g)].flatMap(v=>v[1].trim().split(/\s+/));
  out.endpoints.push(name);out.raw_public_types[name]=raw;out.raw_expanded_types[name]=eraw;
  out.full_public_types[name]=raw.trim();out.full_expanded_types[name]=eraw.trim();
  out.argument_order[name]=args;out.explicit_argument_counts[name]=args.length;
  out.calls[name]=call?{name:call[1],args:call[2].trim().split(/\s+/)}:null;
 });return out;
}
module.exports={declarations,extract};
