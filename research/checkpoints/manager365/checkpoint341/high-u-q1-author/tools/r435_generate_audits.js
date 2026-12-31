return function(I){
 const Z=JSON.parse(I.HELPERS),E=Function(Z.E+";return {apiDecl,binderArgs};")(),R=Function(Z.R+";return {topBoundary,maskLeanPreservingLength};")(),H=Function(Z.H)();
 const clean=s=>s.slice(0,R.maskLeanPreservingLength(s).trimEnd().length).trimEnd();
 const names=[...I.SOURCE.matchAll(/^(?:private )?(?:def|theorem) ([A-Za-z_][A-Za-z0-9_']*)/gm)].map(m=>m[1]);
 const ds=names.map(n=>{const d=E.apiDecl(I.SOURCE,n,H.ident(I.SOURCE).git_blob);return{...d,body:clean(d.body),declaration:clean(d.declaration)};});
 const own=ds.filter(d=>!/^private\b/.test(d.header)),ns=own[0].namespace;
 const example=d=>d.kind==="theorem"?d.header.replace(new RegExp("^theorem\\s+"+d.name+"\\b"),"example")+" := by\n  exact "+d.qualified+" "+d.args.join(" "):"example "+d.binders+" :\n    "+d.qualified+" "+d.args.join(" ")+" ↔\n    ("+d.body+") := by\n  exact Iff.rfl";
 const assertions=own.map(d=>example(d)+"\n\n#print axioms "+d.qualified).join("\n\n")+"\n";
 const opens=[...I.SOURCE.matchAll(/^open (.+)$/gm)].map(m=>m[0]);
 const localHeader="open "+ns+"\n"+opens.join("\n")+"\n\n";
 const publicBody="import P196."+ns+"\n\nset_option autoImplicit false\nset_option Elab.async false\n\n"+localHeader+assertions;
 const fullPrefix="import P196."+ns+"\n\n";
 const fullSuffix="\n"+localHeader+assertions;
 const fullBody=fullPrefix+I.PARENT_FULL+fullSuffix;
 return{PUBLIC:publicBody,FULL:fullBody,public_queries:own.map(d=>d.qualified),public_inventory:[own.length,own.reduce((n,d)=>n+d.arity,0),own.filter(d=>d.kind==="def").length],full_inverse:{prefix:fullPrefix,suffix:fullSuffix,whole_parent:H.ident(I.PARENT_FULL)},source:H.ident(I.SOURCE)};
};