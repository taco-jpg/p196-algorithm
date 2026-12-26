export function build(c) {
  const declarations=c.declarations.map(d=>"theorem "+d.name+"\n"+d.arguments+" :\n"+d.goal+" := by\n"+d.proof.trimEnd()+"\n").join("\n");
  const source=c.header+Object.values(c.definitions).map(x=>x.trimEnd()).join("\n\n")+"\n\n"+c.copied_back_equation.trimEnd()+"\n\n"+c.private_helpers.trimEnd()+"\n\n"+declarations+"\n"+c.declarations.map(d=>"#print axioms "+d.name).join("\n")+"\n\nend "+c.module+"\n";
  const audit=c.audit_header+c.type_examples.join("\n")+"\n"+c.endpoints.map(e=>"#print axioms "+e).join("\n")+"\n";
  const auditTrimmed=c.audit_header+c.type_examples.map(e=>e.trimEnd()).join("\n\n")+"\n\n"+c.endpoints.map(e=>"#print axioms "+e).join("\n")+"\n";
  if(audit!==auditTrimmed) throw Error("audit envelope mismatch");
  return {source,audit};
}
