"use strict";const I=input;
if(!I.parent_source.includes(I.parent_header))throw Error("missing parent header");
const imports=I.imports.map(x=>"import "+x+"\n").join("");
const opened=I.opens+"\n"+I.extra_opens.map(x=>"open "+x+"\n").join("");
const header=I.parent_header.replace("theorem "+I.old_name,"theorem "+I.new_name).trimEnd()+" ∧\n"+I.extra_branch+" ";
const source=imports+"\n/-! "+I.note+" -/\nnamespace "+I.namespace+"\n"+opened+"\n"+I.declarations+"\n"+header+":= "+I.proof+"\n#print axioms "+I.new_name+"\nend "+I.namespace+"\n";
const audit="import "+I.module+"\n"+opened+"open "+I.namespace+"\n\n"+header.replace("theorem "+I.new_name,"example")+":= by\n  exact "+I.new_name+" t ell W d e g hCommon hK3\n\n#print axioms "+I.namespace+"."+I.new_name+"\n";
return{source,audit,header};