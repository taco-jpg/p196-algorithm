export function build(c) {
  const definitions=Object.values(c.definitions).map(s=>s.trimEnd()).join("\n\n")+"\n\n";
  const copies=Object.values(c.copied_helpers).map(s=>s.trimEnd()).join("\n\n")+"\n\n";
  const emit=d=>"theorem "+d.name+"\n"+d.arguments+" :\n"+d.goal+" := by\n"+d.proof+"\n";
  const source=c.header+definitions+copies+c.private_helpers+
    c.declarations.slice(0,2).map(emit).join("")+c.consumer_helpers+emit(c.declarations[2])+
    c.declarations.map(d=>"#print axioms "+d.name).join("\n")+"\n\nend "+c.module+"\n";
  const audit=c.audit_header+c.type_examples.join("\n")+"\n"+
    c.endpoints.map(n=>"#print axioms "+n).join("\n")+"\n";
  return {source,audit};
}
