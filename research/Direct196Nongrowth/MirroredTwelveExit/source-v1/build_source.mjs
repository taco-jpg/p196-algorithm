export function build(c) {
  const definitions=Object.values(c.definitions).map(x=>x.trimEnd()).join("\n\n")+"\n\n";
  const copies=Object.values(c.copied_p_column).map(x=>x.trimEnd()).join("\n\n")+"\n\n"+c.copied_base.trimEnd()+"\n\n";
  const declarations=c.declarations.map(d=>"theorem "+d.name+"\n"+d.arguments+" :\n"+d.goal+" := by\n"+d.proof).join("\n");
  const source=c.header+definitions+copies+c.private_helpers+declarations+"\n"+c.declarations.map(d=>"#print axioms "+d.name).join("\n")+"\n\nend "+c.module+"\n";
  const audit=c.audit_header+c.type_examples.join("\n")+"\n"+c.endpoints.map(x=>"#print axioms "+x).join("\n")+"\n";
  return {source,audit};
}
