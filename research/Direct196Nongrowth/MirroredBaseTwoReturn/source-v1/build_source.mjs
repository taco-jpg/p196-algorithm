export function render(c,m) {
  const source=c.imports.map(x=>"import "+x+"\n").join("")+"\n"+c.comment+"\nnamespace "+c.module+"\n"+c.opens+c.copied_helpers+c.new_helpers+"theorem "+c.name+"\n"+c.arguments+" :\n"+c.goal+" := by\n"+c.proof+"\n#print axioms "+c.module+"."+c.name+"\nend "+c.module+"\n";
  const audit=m.audit_header+m.type_examples.join("\n")+"\n#print axioms "+c.module+"."+c.name+"\n";
  return {source,audit};
}
