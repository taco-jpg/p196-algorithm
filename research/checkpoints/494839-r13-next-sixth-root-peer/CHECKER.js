function reviewNextSixth(I,H){
 const checks=[],ck=(label,pass)=>checks.push({label,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=(a,b)=>!!a&&!!b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const im=s=>Array.from(s.matchAll(/^import\s+([^\r\n]+)$/gm),m=>m[1].trim()).flatMap(x=>x.split(/\s+/));
 const W=new Map(I.api.whole_sources.map(x=>[x.module,x])),D=new Map([...I.api.retained_defining_contracts,...I.api.own_declarations].map(x=>[x.module+"::"+x.qualified_name,x]));
 ck("whole count",W.size===108);ck("declaration count",D.size===1509);
 for(const w of W.values()){ck("source "+w.module,pin(H.textPin(w.full_source),w.source));ck("imports "+w.module,eq(im(w.full_source),w.imports));}
 for(const d of D.values()){const w=W.get(d.module);ck("binding "+d.qualified_name,pin(w?.source,d.source));ck("body "+d.qualified_name,w?.full_source.slice(d.source_start_utf16,d.source_start_utf16+d.full_declaration.length)===d.full_declaration);ck("identity "+d.qualified_name,pin(H.textPin(d.full_declaration),d.declaration_identity));ck("type "+d.qualified_name,d.full_declaration.startsWith(d.full_type));}
 for(const b of I.baseline.whole_sources){ck("prior source "+b.module,pin(W.get(b.module)?.source,b.source));ck("prior imports "+b.module,eq(W.get(b.module)?.imports,b.imports));}
 for(const b of I.baseline.retained_contracts){const d=D.get(b.module+"::"+b.qualified_name);ck("prior header "+b.qualified_name,pin(H.textPin(d?.full_type||""),b.full_type));ck("prior body "+b.qualified_name,pin(H.textPin(d?.full_declaration||""),b.full_declaration));}
 for(const d of I.api.direct_contracts)ck("direct "+d.qualified_name,eq(d,D.get(d.module+"::"+d.qualified_name)));
 for(const b of I.api.direct_private_helper_bindings){ck("private binding "+b.local_alias,pin(W.get(b.binding_module)?.source,b.binding_source)&&W.get(b.binding_module)?.full_source.includes(b.full_binding));ck("private target "+b.local_alias,pin(W.get(b.target_module)?.source,b.target_source)&&eq(D.get(b.target_module+"::"+b.target_qualified_name),b.target_declaration));ck("private names "+b.local_alias,b.full_binding.includes(String.fromCharCode(96)+b.target_module)&&b.full_binding.includes(String.fromCharCode(96)+b.target_qualified_name));}
 for(const [i,s] of I.index.subjects.entries()){
 const raw=I.own[i],inv=I.inverse.new_files.find(x=>x.module===s.module);
 ck("own source "+s.module,pin(H.textPin(raw),s.source)&&W.get(s.module)?.full_source===raw);
 ck("own imports "+s.module,eq(im(raw),s.imports));
 ck("inventory "+s.module,eq(Array.from(raw.matchAll(/^(?:private\s+)?(?:def|theorem|abbrev|structure)\s+([A-Za-z0-9_']+)/gm),m=>m[1]),I.api.own_declarations.filter(d=>d.module===s.module).map(d=>d.name)));
 ck("audits "+s.module,eq(Array.from(raw.matchAll(/^#print axioms ([^\r\n]+)$/gm),m=>m[1]),s.ordered_audits.map(x=>x.name)));
 ck("proof escapes "+s.module,!/\b(sorry|admit|sorryAx|unsafe|native_decide)\b|^\s*axiom\b/m.test(raw));
 const apply=(s,ops)=>{for(const o of ops){ck("inverse match "+s.length,s.slice(o.offset_utf16,o.offset_utf16+o.before.length)===o.before);s=s.slice(0,o.offset_utf16)+o.after+s.slice(o.offset_utf16+o.before.length);}return s;};
 ck("inverse "+s.module,inv.full_before===""&&apply(inv.full_before,inv.operations)===raw&&apply(inv.full_after,inv.inverse_operations)===""&&pin(inv.after,s.source));
 }
 const A=I.own[1];
 for(const [label,t] of [["caller",I.api.original_caller.full_binders+" :"],["same n","flow.nvalue.trans seed.nvalue.symm"],["width","(by have h:=old.width_nine; omega)"],["same carry","seed.L1cut.symm.trans selected.2.1"],["prior","prior : Terminal5TenThreeNineEightSixth.OriginalProfile"],["history","prior : Terminal5TenThreeNineEightSixth.ReturnEightHistory"]])ck(label,A.includes(t));
 return {schema:"P196_ROOT_NEXT_SIXTH_PEER_CHECKS_V1",status:"STATIC_SOURCE_API_ONLY",check_count:checks.length,findings:checks.filter(x=>!x.pass),checks,source_invocations:0};
}