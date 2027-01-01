"use strict";
return function generate(I) {
 const req=k=>{if(typeof I[k]!=="string")throw Error("Missing exact input "+k);return I[k];};
 const helpers=JSON.parse(req("HELPERS")),E=Function(helpers.E+";return {apiDecl,binderArgs};")();
 const P=Function(req("PARSER"))(),R=Function(helpers.R+";return {maskLeanPreservingLength};")();
 const clean=x=>typeof x==="string"?x.slice(0,R.maskLeanPreservingLength(x).trimEnd().length).trimEnd():x;
 const source=req("SOURCE"),parent=req("PARENT_FULL"),donor=req("ONE_TEN_TRANSPORT_FULL");
 const ns="Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTransport";
 const names=[...source.matchAll(/^(?:def|theorem) (\S+)/gm)].map(m=>m[1]);
 const declarations=names.map(n=>{const d=E.apiDecl(source,n,"SOURCE");d.body=clean(d.body);d.declaration=clean(d.declaration);return d;});
 const opens=[...source.matchAll(/^open [^\n]+/gm)].map(m=>m[0]);
 function block(d){
  const args=d.args.length?" "+d.args.join(" "):"";
  if(d.kind==="def")return "example "+d.binders+" :\n    "+d.qualified+args+" ↔\n  ("+d.body+") := by\n  exact Iff.rfl\n\n#print axioms "+d.qualified+"\n";
  return "example "+d.binders+" :\n    "+d.type+" := by\n  exact "+d.qualified+args+"\n\n#print axioms "+d.qualified+"\n";
 }
 const header="import P196."+ns+"\n\nset_option autoImplicit false\nset_option Elab.async false\n\nopen "+ns+"\n"+opens.join("\n")+"\n\n";
 const publicAudit=header+declarations.map(block).join("\n");
 const queries=["OneTenCanonicalWalk","OneTenExitData","one_ten_to_existing_exit"].map(n=>"Direct196Nongrowth.TwoEntryTenOneVariableTransport."+n);
 const all=P.blocks(donor),old=P.blocks(parent),selected=queries.map(q=>{const found=all.filter(b=>b.query===q);if(found.length!==1)throw Error("Expected one donor assertion "+q);if(old.some(b=>b.query===q))throw Error("Already in parent "+q);return found[0];});
 for(const name of ["OneTenReturnAt","OneTenTwoStepData"]){const q="Direct196Nongrowth.TwoEntryTenOneTwoStepReturn."+name,a=all.filter(b=>b.query===q),b=old.filter(b=>b.query===q);if(a.length!==1||b.length!==1||a[0].block!==b[0].block)throw Error("Shared donor assertion "+name);}
 const donorOpens=[...new Set(selected.flatMap(b=>b.opens))].map(s=>"open "+s).join("\n");
 const donorSuffix="\n-- R458: three exact missing OneTen transport assertions; two shared definitions already occur literally above.\n\n"+donorOpens+"\n\n"+selected.map(b=>b.block+"\n\n#print axioms "+b.query+"\n").join("\n");
 const publicSuffix="\n-- R458: six complete additive contracts; all parent assertions remain literal.\n\n"+publicAudit.slice(publicAudit.indexOf("\n")+1);
 const oldImport=parent.split("\n")[0],newImport="import P196."+ns;
 return {public:publicAudit,full:newImport+parent.slice(oldImport.length)+donorSuffix+publicSuffix,donorSuffix,publicSuffix,oldImport,newImport,donorQueries:queries};
};