"use strict";
return function generate(I) {
  const required=(k)=>{if(typeof I[k]!=="string")throw Error("Missing input "+k);return I[k];};
  const helpers=JSON.parse(required("HELPERS"));
  const E=Function(helpers.E+";return {apiDecl,binderArgs};")();
  const source=required("SOURCE"),parent=required("PARENT_FULL");
  const ns="Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorTransport";
  const names=[...source.matchAll(/^(?:def|theorem) (\S+)/gm)].map(m=>m[1]);
  const declarations=names.map(n=>E.apiDecl(source,n,"SOURCE"));
  const opens=[...source.matchAll(/^open [^\n]+/gm)].map(m=>m[0]);
  const header="import P196."+ns+"\n\nset_option autoImplicit false\nset_option Elab.async false\n\nopen "+ns+"\n"+opens.join("\n")+"\n\n";
  function block(d){
    const args=d.args.length?" "+d.args.join(" "):"";
    if(d.kind==="def")return "example "+d.binders+" :\n    "+d.qualified+args+" ↔\n  ("+d.body+") := by\n  exact Iff.rfl\n\n#print axioms "+d.qualified+"\n";
    return "example "+d.binders+" :\n    "+d.type+" := by\n  exact "+d.qualified+args+"\n\n#print axioms "+d.qualified+"\n";
  }
  const publicAudit=header+declarations.map(block).join("\n");
  const oldImport=parent.split("\n")[0],newImport="import P196."+ns;
  const suffix="\n-- R454: complete new contracts; inherited assertions above remain literal.\n\n"+publicAudit.slice(publicAudit.indexOf("\n")+1);
  return {public:publicAudit,full:newImport+parent.slice(oldImport.length)+suffix};
};