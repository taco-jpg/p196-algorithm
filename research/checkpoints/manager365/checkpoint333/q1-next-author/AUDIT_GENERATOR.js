"use strict";
return function generate(source,parentFull,scanner){
 const S=Function(scanner)(),D=S.scan(source).filter(d=>!d.private);
 const ns=D[0].namespace,module="P196."+ns;
 const opens=[...source.matchAll(/^open [^\n]+$/gm)].map(x=>x[0]).concat("open "+ns);
 const header="import "+module+"\n\n"+opens.join("\n")+"\n\nset_option autoImplicit false\nset_option Elab.async false\n\n";
 const sections=D.map(d=>{
  const target=d.qualified+" "+d.args.join(" ");
  return d.kind==="def"?
   "example "+d.binders+" :\n    "+target+" ↔\n    ("+d.body+") := by\n  exact Iff.rfl\n\n#print axioms "+d.qualified+"\n":
   "example "+d.binders+" :\n    "+d.type+" := by\n  exact "+target+"\n\n#print axioms "+d.qualified+"\n";
 });
 const publicAudit=header+sections.join("\n");
 const fullAudit="import "+module+"\n"+parentFull+"\n"+publicAudit.replace(/^import [^\n]+\n\n/,"");
 return {publicAudit,fullAudit};
};