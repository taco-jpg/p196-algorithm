"use strict";
const I=input;
const imports=I.imports.map(x=>"import "+x).join("\n");
const source=imports+"\n\n/-! "+I.note+" -/\nnamespace "+I.namespace+"\n"+I.opens+"\n"+I.options+"\n\n"+I.declarations+"\n"+I.header+" := "+I.proof+"\n#print axioms checked_coverage\n#print axioms "+I.endpoint+"\nend "+I.namespace+"\n";
const audit="import "+I.module+"\n"+I.opens+"\nopen "+I.namespace+"\n"+I.options+"\n\n"+I.coverage_audit+"\n\n"+I.header.replace("theorem "+I.endpoint,"example")+" := by\n  exact "+I.endpoint+" t ht d L hd hL hK\n\n#print axioms "+I.namespace+".checked_coverage\n#print axioms "+I.namespace+"."+I.endpoint+"\n";
return {source,audit};
