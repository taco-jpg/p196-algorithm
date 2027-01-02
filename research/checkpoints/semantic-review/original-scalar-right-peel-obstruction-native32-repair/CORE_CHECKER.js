return function check(I,H){
 const R=[];const a=(label,ok)=>R.push({label,ok:!!ok});
 const inv=I.inverse,old=inv.before_utf8,now=I.source,edits=inv.ordered_edits||inv.edits;
 a("whole prior source identity",H.equal(H.textPin(old),inv.before));
 a("whole current source identity",H.equal(H.textPin(now),inv.after));
 a("whole inverse after text",inv.after_utf8===now);
 a("diagnostic identity",H.equal(H.textPin(I.diagnostic),I.diagnosticPin));
 a("driver identity retained",H.equal(H.textPin(I.driver),I.driverPin));
 let f=old;for(let i=0;i<edits.length;i++){const e=edits[i],at=f.indexOf(e.before);a("edit "+i+" unique before",at>=0&&f.indexOf(e.before,at+1)<0);a("edit "+i+" sequential extent",at===(e.at_utf16??e.start_utf16));if(at>=0)f=f.slice(0,at)+e.after+f.slice(at+e.before.length);}
 a("whole forward reconstruction",f===now);
 let b=now;for(const e of [...edits].reverse()){const at=b.indexOf(e.after);a("reverse edit unique after",at>=0&&b.indexOf(e.after,at+1)<0);if(at>=0)b=b.slice(0,at)+e.before+b.slice(at+e.after.length);}
 a("whole reverse reconstruction",b===old);
 const ds=H.contractDeclarations(old),ns=H.contractDeclarations(now);
 a("declaration count",ds.length===I.expectedDecls&&ns.length===ds.length);
 for(let i=0;i<ds.length;i++){a("declaration "+i+" name",ds[i].name===ns[i].name);a("declaration "+i+" header literal",ds[i].full_header===ns[i].full_header);a("declaration "+i+" visibility literal",ds[i].private===ns[i].private);if(!I.changed.includes(ds[i].name))a("declaration "+i+" whole body literal",ds[i].full_declaration===ns[i].full_declaration);}
 const pub=ds.filter(d=>!d.private),npub=ns.filter(d=>!d.private);
 a("public type count",pub.length===I.expectedTypes&&npub.length===pub.length);
 for(let i=0;i<pub.length;i++)a("public type "+i+" complete type literal",H.typeFromHeader(pub[i].full_header)===H.typeFromHeader(npub[i].full_header));
 const audits=s=>s.split("\n").filter(x=>x.trim().startsWith("#print axioms")).map(x=>x.trim());
 a("source audit commands literal",H.equal(audits(old),audits(now)));
 a("ordered source and driver audits",H.equal(audits(now),audits(I.driver)));
 a("expected audit count",audits(now).length===I.expectedAudits);
 a("driver example count",(I.driver.match(/\bexample\b/g)||[]).length===I.expectedTypes);
 a("no source admissions inferred",I.execution.source_compiler_invocations===0&&I.execution.imported_driver_invocations===0);
 return {schema:"NARROW_BODY_INVERSE_CHECKS",comparisons:R.length,failures:R.filter(x=>!x.ok),records:R};
};