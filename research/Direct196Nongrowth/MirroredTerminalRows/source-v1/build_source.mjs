export function build(c) {
  const copies=Object.values(c.copied).map(v=>v.trimEnd()).join("\n\n")+"\n\n";
  const d=c.public;
  const source=c.header+copies+c.private_upper+"\ntheorem "+d.name+"\n"+d.arguments+" :\n"+d.goal+" := by\n"+d.proof+"\n#print axioms "+d.name+"\n\nend "+c.module+"\n";
  const audit=c.audit_header+c.type_example+"\n#print axioms "+c.endpoint+"\n";
  return {source,audit};
}
