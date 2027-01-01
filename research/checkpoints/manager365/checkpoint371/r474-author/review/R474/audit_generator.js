"use strict";
return function generate(I){
 const req=k=>{if(typeof I[k]!=="string")throw Error("Missing "+k);return I[k];};
 const helpers=JSON.parse(req("HELPERS")),E=Function(helpers.E+";return {apiDecl};")(),R=Function(helpers.R+";return {maskLeanPreservingLength};")();
 const clean=x=>x.slice(0,R.maskLeanPreservingLength(x).trimEnd().length).trimEnd();
 const source=req("SOURCE"),parent=req("PARENT_FULL"),ns="Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExceptionalTwelvePredecessor";
 const own=[...source.matchAll(/^(?:def|theorem) (\S+)/gm)].map(m=>{const d=E.apiDecl(source,m[1],"SOURCE");d.body=clean(d.body);return d;});
 function block(d){const args=" "+d.args.join(" ");return "example "+d.binders+" :\n    "+(d.kind==="def"?d.qualified+args+" ↔\n  ("+d.body+")":d.type)+" := by\n  exact "+(d.kind==="def"?"Iff.rfl":d.qualified+args)+"\n\n#print axioms "+d.qualified+"\n";}
 const opens=[...source.matchAll(/^open [^\n]+/gm)].map(m=>m[0]);
 const header="import P196."+ns+"\n\nset_option autoImplicit false\nset_option Elab.async false\n\nopen "+ns+"\n"+opens.join("\n")+"\n\n";
 const publicAudit=header+own.map(block).join("\n");
 const suffix="\n-- R474: four additive contracts; the entire corrected R473 audit remains literal.\n\n"+publicAudit.slice(publicAudit.indexOf("\n")+1);
 const oldImport=parent.split("\n")[0],newImport="import P196."+ns;
 return{public:publicAudit,full:newImport+parent.slice(oldImport.length)+suffix,oldImport,newImport,suffix};
};