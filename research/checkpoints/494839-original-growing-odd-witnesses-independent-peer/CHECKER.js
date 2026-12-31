(function(p,H){
 const checks=[],ok=(id,v)=>checks.push({id,ok:!!v}),eq=H.equal,im=s=>Array.from(s.matchAll(/^import ([^\n]+)$/gm),m=>m[1].trim());
 const a=JSON.parse(p.api.raw),o=JSON.parse(p.old_api.raw),s=p.source.raw,d=p.driver.raw,c=JSON.parse(p.providers.raw),g=JSON.parse(p.current_bindings.raw),ns=a.subject.module;
 for(const [k,v]of Object.entries(p))ok(k+":identity",eq(H.textPin(v.raw),v.pin));
 ok("source:api",s===a.subject.source_text&&eq(p.source.pin,a.subject.source));ok("source:import",eq(im(s),a.subject.imports)&&eq(im(s),["P196.OriginalArithmeticGuard.CollaredNine"]));
 const decl=[...a.own_declarations,...a.private_declarations],old=[...o.own_declarations,...o.private_declarations];
 ok("count:14_public",a.own_declarations.length===14);ok("count:one_private",a.private_declarations.length===1);
 ok("declarations:exact_names",eq(Array.from(s.matchAll(/^(?:private )?(?:def|theorem) (\w+)/gm),m=>m[1]).sort(),decl.map(x=>x.name).sort()));
 for(const x of decl){const prev=old.find(y=>y.name===x.name);
  ok(x.name+":source_pin",eq(x.source,p.source.pin));ok(x.name+":whole_slice",s.slice(x.source_start_utf16,x.source_end_utf16)===x.full_declaration);
  ok(x.name+":unique",s.indexOf(x.full_declaration)===s.lastIndexOf(x.full_declaration));ok(x.name+":header_hash",eq(H.textPin(x.full_header),x.header_identity));ok(x.name+":body_hash",eq(H.textPin(x.full_declaration),x.declaration_identity));
  ok(x.name+":full_header",x.full_declaration.startsWith(x.full_header+" :="));ok(x.name+":name",x.module===ns&&x.qualified_name===ns+"."+x.name);
  ok(x.name+":unchanged_header",prev&&prev.full_header===x.full_header);ok(x.name+":unchanged_body",prev&&prev.full_declaration===x.full_declaration);
 }
 const au=Array.from(s.matchAll(/^#print axioms (\S+)$/gm),m=>ns+"."+m[1]);
 ok("audits:source",eq(au,a.ordered_audits)&&au.length===8);ok("audits:unchanged",eq(au,o.ordered_audits));
 ok("driver:api",a.imported_type_driver.source_text===d&&eq(a.imported_type_driver.source,p.driver.pin));ok("driver:count",a.imported_type_driver.public_type_count===14);ok("driver:api_audits",eq(au,a.imported_type_driver.audits));
 ok("driver:ordered_audits",eq(au,Array.from(d.matchAll(/^#print axioms (\S+)$/gm),m=>m[1])));ok("driver:import",eq(im(d),[ns]));ok("driver:noncomputable",d.includes("\nnoncomputable section\n")&&d.trimEnd().endsWith("\nend"));
 const examples=d.split(/\n(?=example\b)/).slice(1).map(x=>x.split(/\n\n#print axioms/)[0].trim());ok("driver:14_examples",examples.length===14);
 for(let i=0;i<a.own_declarations.length;i++){const r=a.own_declarations[i],h=r.full_header.replace(new RegExp("^"+r.kind+" "+r.name+"\\b"),"example"),args=/^example \(i : Fin 7\) \(t : Fin 3\)/.test(h)?" i t":/^example \(i : Fin 7\)/.test(h)?" i":/^example \(t : Fin 3\)/.test(h)?" t":"";ok("driver:"+r.name,examples[i]===h+" := "+r.qualified_name+args);}
 const inv=JSON.parse(p.inverse.raw);ok("inverse:two_changes",inv.changes.length===2);ok("inverse:no_invocations",inv.source_invocations===0);
 for(let i=0;i<2;i++){const r=inv.changes[i],before=i?p.old_driver:p.old_source,after=i?p.driver:p.source;
  ok("inverse"+i+":before",r.before===before.raw&&eq(r.prior,before.pin));ok("inverse"+i+":after",r.after===after.raw&&eq(r.current,after.pin));
  ok("inverse"+i+":one_site",r.before.split(r.remove).length===2&&r.after.split(r.insert).length===2);
  ok("inverse"+i+":forward",r.before.replace(r.remove,r.insert)===r.after);ok("inverse"+i+":reverse",r.after.replace(r.insert,r.remove)===r.before);
  ok("inverse"+i+":exact_open",r.insert===r.remove+"open Agent104.DFASafety.FinitePrefixCertificate\n");
 }
 for(const [name,txt]of[["source",s],["driver",d]]){ok(name+":core_namespace",txt.includes("open Agent104.DFASafety.FinitePrefixCertificate"));ok(name+":autoImplicit",txt.includes("set_option autoImplicit false"));ok(name+":async",txt.includes("set_option Elab.async false"));}
 ok("source:no_escape",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(s.replace(/\/-[\s\S]*?-\//g,"")));
 const ai=a.accepted_import,rec=JSON.parse(p.receipt.raw),qr=JSON.parse(p.qualified_receipt.raw),tr=JSON.parse(p.type_receipt.raw);
 for(const [n,k]of[["receipt","receipt"],["qualified_receipt","qualified_receipt"],["type_receipt","imported_type_receipt"]])ok("accepted:"+n+":pin",eq(ai[k],p[n].pin));
 ok("accepted:source",eq(ai.source,rec.source));ok("accepted:object",eq(ai.object,rec.candidate_object));ok("accepted:status",rec.status==="PASS"&&rec.adoptable_object===true&&rec.exit_code===0);
 ok("accepted:qualified_original",eq(qr.original,rec));ok("accepted:qualified_type",eq(qr.imported_type_audit,tr));ok("accepted:qualified_status",qr.status==="PASS"&&qr.usable_fresh_object===true);
 ok("accepted:type_status",tr.status==="PASS"&&tr.public_type_count===6&&tr.original_subject_proof_recompilations===0&&tr.accepted_provider_source_invocations===0);ok("accepted:audits",eq(rec.printed_axioms.map(x=>x.declaration),ai.ordered_declarations)&&rec.printed_axioms.length===5);
 const rows=[ai,...a.existing_provider_catalogue];ok("providers:nine",rows.length===9);
 for(const row of rows){const cur=g.providers.find(x=>x.module===row.module),id="provider:"+row.module;ok(id+":present",!!cur);ok(id+":source",cur&&eq(cur.source,row.source));ok(id+":object",cur&&eq(cur.object,row.object));
  if(row.complete_source_locator){const loc=row.complete_source_locator,raw=loc.json_path.reduce((v,k)=>v[k],c),bind=row.actual_binding_locator.json_path.reduce((v,k)=>v[k],c);ok(id+":container",eq(loc.container,p.providers.pin));ok(id+":whole_source",eq(H.textPin(raw),row.source));ok(id+":imports",eq(im(raw),row.imports));ok(id+":historical_source",eq(bind.source,row.source));ok(id+":historical_object",eq(bind.object,row.object));}
 }
 const core=c.whole_provider_sources.find(x=>/Core$/.test(x.module)).source_text,num=c.whole_provider_sources.find(x=>/Numeric$/.test(x.module)).source_text;
 ok("core:finite_decidable_ready",core.includes("∀ i : Fin (width w)")&&core.includes("instance (w : Word) : Decidable (Ready w)"));ok("core:literal_original_step",core.includes("def stepWord (w : Word) : Word :=\n  foldPrefix (nextWidth (columns w) (width w))\n    (nextColumns (columns w) (width w))"));
 ok("numeric:residue_order",num.includes("theorem G_iff_foldedResidue33 (w : Word) :\n    G w ↔\n      w = (⟨[7], some 18⟩ : Word) ∨\n      w = (⟨[15], some 16⟩ : Word) ∨\n      foldedResidue33 w = 11 ∨ foldedResidue33 w = 22"));
 ok("guard:injection",s.includes("exact Or.inr (Or.inr (predecessor_residue i t))"));ok("two_step:same_witness",s.includes("rw [predecessor_image]\n  exact collar_image i t"));
 ok("scope:finite_lengths",s.includes("def stockLength (t : Fin 3) : Nat := 2 * t.val + 1"));ok("scope:no_global_claim",!/\b(Closed|Safe|accepts|orbit|196)\b/.test(decl.map(x=>x.full_header).join("\n")));ok("scope:uncompiled",a.status==="SOURCE_ONLY_UNCOMPILED");
 ok("diagnostic:pin",eq(a.diagnostic,p.diagnostic.pin));ok("diagnostic:program_pin",eq(a.diagnostic_program,p.diagnostic_program.pin));
 const diag=JSON.parse(p.diagnostic.raw);ok("diagnostic:21_authored_rows",diag.length===21&&diag.every(x=>x.direct_verified===true));ok("diagnostic:length_scope",eq([...new Set(diag.map(x=>x.n))].sort((x,y)=>x-y),[1,3,5]));ok("diagnostic:cap_scope",new Set(diag.map(x=>[x.a,x.b,x.c].join(","))).size===7);
 return {schema:"P196_GROWING21_INDEPENDENT_STATIC_CHECKS_V1",comparisons:checks.length,checks,failures:checks.filter(x=>!x.ok),scope:"Static text/hash/contract comparison only. No source/certificate/diagnostic evaluation, Lean invocation, binary download or ref action."};
})
