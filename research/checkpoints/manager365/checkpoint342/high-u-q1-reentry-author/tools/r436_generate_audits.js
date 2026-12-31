return function(I){
 const Z=JSON.parse(I.HELPERS),E=Function(Z.E+";return {apiDecl,binderArgs};")(),R=Function(Z.R+";return {topBoundary,maskLeanPreservingLength};")(),H=Function(Z.H)(),P=Function(I.PARSER)();
 const clean=s=>s.slice(0,R.maskLeanPreservingLength(s).trimEnd().length).trimEnd();
 const ds=[...I.SOURCE.matchAll(/^(?:private )?(?:def|theorem) ([A-Za-z_][A-Za-z0-9_']*)/gm)].map(m=>{const d=E.apiDecl(I.SOURCE,m[1],H.ident(I.SOURCE).git_blob);return{...d,body:clean(d.body),declaration:clean(d.declaration)};});
 const own=ds.filter(d=>!d.header.startsWith("private ")),ns=own[0].namespace;
 const example=d=>d.kind==="theorem"?d.header.replace(new RegExp("^theorem\\s+"+d.name+"\\b"),"example")+" := by\n  exact "+d.qualified+" "+d.args.join(" "):"example "+d.binders+" :\n    "+d.qualified+" "+d.args.join(" ")+" ↔\n    ("+d.body+") := by\n  exact Iff.rfl";
 const assertions=own.map(d=>example(d)+"\n\n#print axioms "+d.qualified).join("\n\n")+"\n";
 const localHeader="open "+ns+"\n"+[...I.SOURCE.matchAll(/^open (.+)$/gm)].map(m=>m[0]).join("\n")+"\n\n";
 const PUBLIC="import P196."+ns+"\n\nset_option autoImplicit false\nset_option Elab.async false\n\n"+localHeader+assertions;
 const old=P.blocks(I.PARENT_FULL),prior=new Map(old.map(x=>[x.query,x])),other=P.blocks(I.VARIABLE_FULL);
 const common=other.filter(x=>prior.has(x.query)),missing=other.filter(x=>!prior.has(x.query));
 for(const x of common)if(prior.get(x.query).block!==x.block)throw Error("Conflicting inherited contract "+x.query);
 const missingBody=missing.map(x=>x.block+"\n\n#print axioms "+x.query).join("\n\n")+"\n";
 const prefix="import P196."+ns+"\n\n",suffix="\n"+localHeader+missingBody+"\n"+assertions;
 return{PUBLIC,FULL:prefix+I.PARENT_FULL+suffix,source:H.ident(I.SOURCE),public_inventory:[own.length,own.reduce((n,d)=>n+d.arity,0),own.filter(d=>d.kind==="def").length],common:common.map(x=>x.query),missing:missing.map(x=>({query:x.query,block:x.block})),inverse:{prefix,suffix,parent:H.ident(I.PARENT_FULL),variable:H.ident(I.VARIABLE_FULL)}};
};