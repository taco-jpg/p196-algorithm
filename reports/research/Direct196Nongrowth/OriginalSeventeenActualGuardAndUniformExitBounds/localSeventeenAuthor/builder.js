"use strict";
if(input.arguments.length!==17)throw Error("expected17");
const helpers=input.literal_helpers.map(x=>x.raw.trimEnd()).join("\n\n");
const source=input.header+helpers+"\n\n"+input.scalars.trimEnd()+"\n\n"+
 "theorem "+input.endpoint+"\n    "+input.signature+" := by\n"+input.proof+
 "\n#print axioms "+input.endpoint+"\nend "+input.module+"\n";
const audit=input.auditHeader+"example "+input.signature+" := by\n  exact "+
 input.module+"."+input.endpoint+" "+input.arguments.join(" ")+"\n\n#print axioms "+
 input.module+"."+input.endpoint+"\n";
return JSON.stringify({source,audit},null,2)+"\n";