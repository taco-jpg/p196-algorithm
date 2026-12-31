function checkR14Thirteen(a,P){
const checks=[],C=(name,ok)=>checks.push({name,ok:!!ok}),eq=P.equal;
const pin=(n,s,p)=>{const q=P.textPin(s);for(const k of ["git_blob","bytes","sha256"])C(n+"."+k,q[k]===p[k]);};
const ws=new Map();
for(const w of [...a.whole_supporting_sources,...a.subjects]){C("whole.unique."+w.module,!ws.has(w.module));ws.set(w.module,w);pin("whole."+w.module,w.full_source,w.source);}
for(const s of a.subjects){C("source.no.placeholder."+s.module,!/\b(sorry|admit|axiom)\b|#(eval|reduce)|native_decide|\bby_contra\b/.test(s.full_source));C("audit.order."+s.module,eq(s.full_source.split("\n").filter(l=>l.startsWith("#print axioms ")),s.parsed.audits.map(a=>a.command)));
for(const d of s.parsed.declarations){C("own.source."+d.qualified_name,eq(d.source,s.source));C("own.offset."+d.qualified_name,s.full_source.slice(d.source_start_utf16,d.source_start_utf16+d.full_declaration.length)===d.full_declaration);C("own.type."+d.qualified_name,d.full_declaration.startsWith(d.full_type));pin("own.decl."+d.qualified_name,d.full_declaration,d.declaration_identity);}
for(const q of s.parsed.audits){const d=s.parsed.declarations.find(d=>d.qualified_name===q.qualified_name);C("audit.public."+q.qualified_name,!!d&&d.visibility!=="private");}}
for(const d of a.defining_contracts){const s=ws.get(d.module);C("contract.source."+d.qualified_name,eq(s?.source,d.source));C("contract.body."+d.qualified_name,s?.full_source.includes(d.full_declaration));C("contract.type."+d.qualified_name,d.full_declaration.startsWith(d.full_type));pin("contract.pin."+d.qualified_name,d.full_declaration,d.declaration_identity);}
for(const b of a.private_aliases){C("alias.local."+b.local_alias,a.subjects[1].full_source.includes(b.local_declaration.full_declaration));C("alias.binding."+b.local_alias,ws.get(b.binding_module)?.full_source.includes(b.full_binding));C("alias.target."+b.local_alias,ws.get(b.target_module)?.full_source.includes(b.target_declaration.full_declaration));C("alias.private."+b.local_alias,b.target_declaration.visibility==="private");}
for(const h of a.historical_pure)pin("history."+h.source.git_blob,h.full_source,h.source);
for(const c of a.corrections)pin("inverse."+c.identity.git_blob,c.full_text,c.identity);
let stage=a.historical_pure[0].full_source;
const c0=a.corrections[0].value,v=c0.replace_all;C("tactic.before",eq(c0.before,a.historical_pure[0].source));C("tactic.after",eq(c0.after,a.historical_pure[1].source));C("tactic.count",stage.split(v.before).length-1===v.count);
stage=stage.split(v.before).join(v.after);C("tactic.forward",stage===a.historical_pure[1].full_source);C("tactic.inverse",stage.split(v.after).join(v.before)===a.historical_pure[0].full_source);
const c1=a.corrections[1].value,[before,after]=c1.replacements[0];C("zero.before",eq(c1.before,a.historical_pure[1].source));C("zero.after",eq(c1.after,a.subjects[0].source));C("zero.unique",stage.split(before).length===2);stage=stage.replace(before,after);C("zero.forward",stage===a.subjects[0].full_source);C("zero.inverse",stage.replace(after,before)===a.historical_pure[1].full_source);
const op=a.historical_pure[0].parsed,np=a.subjects[0].parsed;C("preserved.imports",eq(op.imports,np.imports));C("preserved.options",eq(op.options,np.options));C("preserved.audits",eq(op.audits,np.audits));C("preserved.decl.order",eq(op.declarations.map(d=>d.name),np.declarations.map(d=>d.name)));
for(const d of op.declarations){const n=np.declarations.find(n=>n.name===d.name);C("preserved.type."+d.name,n?.full_type===d.full_type);if(d.name!=="forward_rigid")C("preserved.body."+d.name,n?.full_declaration===d.full_declaration);}
const s=a.subjects[1].full_source;
for(const t of ["seed.width_nine","tail_thirteen_upper width rows hc base hb tail","seed.nvalue.trans forced.1","late.x0value.trans forced.1","col fourteen nthirteen upper1","take_value _ [11,9,7,6,9,9] 6 5","late tail13 firstnine","ActualPrefixForward.partial_edge_forward 79","have len79 : (Q rows base 79).length=width","old.g75cut.trans rec75","old.P76cut.trans rec76","old.P77cut.trans rec77","old.P79cut.trans rec79","firstnine.symm.trans image0"])C("actual.anchor."+t,s.includes(t));
for(const[n,p,d]of[["J75",75,8],["J76",76,8],["J77",77,7],["J78",78,7],["J79",79,7]])C("fresh.late."+n,s.includes(n+".val=H rows base "+p+" "+d));
for(const[n,p,d]of[["J0",0,7],["J1",1,6],["J2",2,6],["J3",3,6],["J4",4,6]])C("fresh.early."+n,s.includes(n+".val=H rows (nextBase base) "+p+" "+d));
C("counts.own40",a.subjects.reduce((n,s)=>n+s.parsed.declarations.length,0)===40);
C("counts.audits20",a.subjects.reduce((n,s)=>n+s.parsed.audits.length,0)===20);
C("no.execution",Object.values(a.execution).every(x=>x===0));
return{schema:"P196_R14_THIRTEEN_INDEPENDENT_BOUNDED_TEXT_CHECKS_V1",status:checks.every(c=>c.ok)?"PASS":"FINDINGS",counts:{checks:checks.length,failed:checks.filter(c=>!c.ok).length},checks,execution:a.execution};
}
