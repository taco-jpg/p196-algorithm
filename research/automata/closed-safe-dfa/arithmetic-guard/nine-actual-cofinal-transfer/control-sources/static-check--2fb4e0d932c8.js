function checkActualTransfer(x,H) {
 const checks=[]; function check(name,ok){checks.push({name,pass:!!ok});}
 const pin=t=>H.textPin(t);
 check("source identity",H.equal(pin(x.source),x.source_pin));
 check("driver identity",H.equal(pin(x.driver),x.driver_pin));
 check("original identity",H.equal(pin(x.original),x.inverse.before));
 let f=x.original; for(const [i,e] of x.inverse.operations.entries()){check("forward region "+i,f.slice(e.before_start_utf16,e.before_start_utf16+e.before.length)===e.before);f=f.slice(0,e.before_start_utf16)+e.after+f.slice(e.before_start_utf16+e.before.length);}
 check("whole forward",f===x.source);
 let r=x.source;for(const [i,e] of [...x.inverse.operations].reverse().entries()){check("reverse region "+i,r.slice(e.after_start_utf16,e.after_start_utf16+e.after.length)===e.after);r=r.slice(0,e.after_start_utf16)+e.before+r.slice(e.after_start_utf16+e.after.length);}
 check("whole reverse",r===x.original);
 check("exact two imports",JSON.stringify([...x.source.matchAll(/^import (.+)$/gm)].map(m=>m[1]))===JSON.stringify(x.imports));
 check("no proof placeholders",!/\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|unsafe)\b/m.test(x.source));
 check("twenty public examples",(x.driver.match(/^example\b/gm)||[]).length===20);
 check("noncomputable driver",x.driver.includes("noncomputable section"));
 check("complete let type delimiter",x.driver.includes("let m := actualLengths q L 8 t ⟨3,by decide⟩;"));
 const literal=[...x.source.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
 const audited=[...x.driver.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
 check("eleven ordered source audits",H.equal(literal,x.audits.map(n=>n.slice(x.module.length+1))));
 check("eleven ordered imported audits",H.equal(audited,x.audits));
 for(const d of x.declarations){check("exact declaration "+d.name,x.source.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);if(!d.private){check("public header retained "+d.name,x.original.includes(d.header));check("public body retained "+d.name,x.original.includes(d.full_declaration));check("public driver references "+d.name,x.driver.includes(x.module+"."+d.name));}}
 check("input profile premise retained",x.source.includes("(hsource : Profile (ActualControl q L threshold seventhPattern [])"));
 check("target profile is dimension nine",x.source.includes("(actualLengths q L 9) tenthProfile"));
 check("reserve offset is two",x.source.includes("hsource (K+2)"));
 check("actual time shift is three",x.source.includes("refine ⟨t+3,by omega,?_,?_⟩"));
 check("distinct zero input theorem",x.source.includes("actual_three_edge_input_zero"));
 check("target maximality not asserted",!/^theorem[^]*?MaximalProfile/m.test(x.source));
 return {schema:"P196_ACTUAL_COFINAL_TRANSFER_STATIC_CHECKS_V1",checks,comparisons:checks.length,findings:checks.filter(r=>!r.pass),scope:"Text, exact identity, inverse, public-interface and explicit-premise checks only. No Lean execution."};
}
