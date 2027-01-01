"use strict";
return function generate(I){
 const req=k=>{if(typeof I[k]!=="string")throw Error("Missing "+k);return I[k];};
 const helpers=JSON.parse(req("HELPERS")),E=Function(helpers.E+";return {apiDecl};")(),P=Function(req("PARSER"))(),R=Function(helpers.R+";return {maskLeanPreservingLength};")();
 const clean=x=>x.slice(0,R.maskLeanPreservingLength(x).trimEnd().length).trimEnd();
 const source=req("SOURCE"),parent=req("PARENT_FULL"),ns="Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneFlat";
 const own=[...source.matchAll(/^(?:def|theorem) (\S+)/gm)].map(m=>{const d=E.apiDecl(source,m[1],"SOURCE");d.body=clean(d.body);return d;});
 function block(d){const args=" "+d.args.join(" ");return "example "+d.binders+" :\n    "+(d.kind==="def"?d.qualified+args+" ↔\n  ("+d.body+")":d.type)+" := by\n  exact "+(d.kind==="def"?"Iff.rfl":d.qualified+args)+"\n\n#print axioms "+d.qualified+"\n";}
 const opens=[...source.matchAll(/^open [^\n]+/gm)].map(m=>m[0]);
 const header="import P196."+ns+"\n\nset_option autoImplicit false\nset_option Elab.async false\n\nopen "+ns+"\n"+opens.join("\n")+"\n\n";
 const publicAudit=header+own.map(block).join("\n");
 const state=E.apiDecl(req("Q1_STATE_OWNER"),"HighNineU11EarlierQOneAt","OWNER");state.body=clean(state.body);
 const core=P.blocks(req("CORE_PUBLIC"));if(core.length!==1)throw Error("Core inventory");
 const donorSuffix="\n-- R459: complete existing Q1 state and exact replacement consumer.\n\n"+core[0].opens.map(s=>"open "+s).join("\n")+"\n\n"+block(state)+"\n"+core[0].block+"\n\n#print axioms "+core[0].query+"\n";
 const publicSuffix="\n-- R459: four additive contracts; all prior assertions remain literal.\n\n"+publicAudit.slice(publicAudit.indexOf("\n")+1);
 const oldImport=parent.split("\n")[0],newImport="import P196."+ns;
 return{public:publicAudit,full:newImport+parent.slice(oldImport.length)+donorSuffix+publicSuffix,oldImport,newImport,donorSuffix,publicSuffix};
};