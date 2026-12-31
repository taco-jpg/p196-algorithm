return function generate(P,raw,actual,inherited){
 const clean=d=>{const declaration=d.declaration.slice(0,P.mask(d.declaration).trimEnd().length).trimEnd();return {...d,declaration,body:declaration.slice(P.top(declaration,":=")+2).trim()};};
 const module=s=>/^namespace\s+(\S+)\s*$/m.exec(P.mask(s))[1];
 const prefix=s=>s.slice(s.indexOf("open "),s.indexOf("\ndef ")).trim();
 function assertion(d){
  const call=d.qualified+" "+d.args.join(" ");
  return d.kind==="def"?
   "example "+d.binders+" :\n    "+call+" ↔\n    ("+d.body+") := by\n  exact Iff.rfl\n\n#print axioms "+d.qualified+"\n":
   "example\n    "+d.binders+" :\n    "+d.type+" := by\n  exact "+call+"\n\n#print axioms "+d.qualified+"\n";
 }
 const rn=module(raw),an=module(actual);
 const imports="import P196."+rn+"\nimport P196."+an+"\n";
 const section=s=>[prefix(s),"open "+module(s),...P.scan(s).map(clean).filter(d=>!d.private).map(assertion)].join("\n\n");
 const sections=section(raw)+"\n\n"+section(actual)+"\n";
 return {public:imports+"\n"+sections,full:imports+inherited+"\n\n"+sections};
};