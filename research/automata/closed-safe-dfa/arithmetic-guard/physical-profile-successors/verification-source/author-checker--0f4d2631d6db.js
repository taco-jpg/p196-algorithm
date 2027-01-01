function verifyPhysicalRepair(I,H){
 const checks=[],eq=(a,b)=>H.equal(a,b),ok=(name,v)=>checks.push({name,pass:!!v});
 const A=I.api, old=I.oldSource, current=A.full_source_utf8, inv=I.inverse;
 ok("old whole identity",eq(H.textPin(old),inv.before));ok("fresh whole identity",eq(H.textPin(current),A.subject.source));
 ok("unchanged driver identity",eq(H.textPin(A.full_driver_utf8),A.subject.driver));
 ok("one changed region",inv.regions.length===1);
 let f=old;for(const r of inv.regions){ok("old exact region",f.slice(r.offset_utf16,r.offset_utf16+r.before.length)===r.before);f=f.slice(0,r.offset_utf16)+r.after+f.slice(r.offset_utf16+r.before.length);}
 ok("whole forward",f===current);let b=current;for(const r of inv.regions.slice().reverse()){ok("new exact region",b.slice(r.offset_utf16,r.offset_utf16+r.after.length)===r.after);b=b.slice(0,r.offset_utf16)+r.before+b.slice(r.offset_utf16+r.after.length);}ok("whole reverse",b===old);
 ok("all25 declarations",A.complete_declarations.length===25);ok("all18 public types",A.public_types.length===18);
 for(const d of A.complete_declarations){const o=I.oldDeclarations.find(x=>x.name===d.name);
  ok(d.name+" complete extent",current.slice(d.start_utf16,d.end_utf16)===d.exact_text);
  ok(d.name+" unchanged header",o.exact_text.startsWith(d.header));
  ok(d.name+" definition identity",eq(H.textPin(d.exact_text),d.declaration_identity));
  ok(d.name+" body delta",d.name==="block_rank"?d.exact_text!==o.exact_text:d.exact_text===o.exact_text);
 }
 for(let i=0;i<A.public_types.length;i++){const t=A.public_types[i],o=I.oldTypes[i],r=I.currentTypeRows[i];
  ok(t.name+" whole header/type",t.header===o.header&&t.full_type===o.full_type&&t.name===o.name);
  ok(t.name+" source header span",current.slice(t.current_source_header_utf16.start,t.current_source_header_utf16.end)===t.header);
  ok(t.name+" driver full example",A.full_driver_utf8.slice(t.driver_example_utf16.start,t.driver_example_utf16.end)===t.full_example&&t.full_example===r.complete_imported_example);
 }
 const audits=s=>s.split("\n").filter(x=>x.startsWith("#print axioms ")).map(x=>x.slice(14));
 ok("source audit order literal",eq(audits(current),A.ordered_source_audits));ok("driver audit order literal",eq(audits(A.full_driver_utf8),A.ordered_driver_audits));
 ok("driver historical source literal",A.full_driver_utf8===I.oldDriver);
 ok("constructor-targeted growth split",current.includes("by_cases hg : growth=0\n      · simp only [profileBlock,if_pos hg] <;> rfl\n      · simp only [profileBlock,if_neg hg] <;> rfl"));
 ok("no proof holes",!/(?:^|\s)(?:sorry|admit|native_decide)(?:\s|$)/m.test(current));
 const C=I.closure;ok("21 qualified providers plus own",C.providers.length===21&&C.module_order.length===22);
 for(const p of C.providers){ok(p.module+" whole source",eq(H.textPin(p.full_source),p.source));ok(p.module+" exact qualification",eq(p.source,p.original_qualification_record.source)&&eq(p.object,p.original_qualification_record.object));ok(p.module+" no invented credit",p.new_full_type_credit===0);}
 const all=new Map(C.providers.map(x=>[x.module,x]));all.set(C.own.module,{...C.own,full_source:current});
 const seen=new Set();for(const m of C.module_order){const p=all.get(m);ok(m+" unique exact module",!!p&&!seen.has(m));for(const dep of p.imports||[])ok(m+" dependency "+dep,!dep.startsWith("P196.")||seen.has(dep));seen.add(m);}
 for(const c of I.contracts.contracts){const p=all.get(c.owner_module);ok(c.owner_module+"."+c.name+" defining contract",p&&eq(c.owner_identity,p.source)&&p.full_source.slice(c.start_utf16,c.end_utf16)===c.exact_text&&eq(H.textPin(c.exact_text),c.declaration_identity));}
 ok("whole old source rejected",A.original_failure.record.status==="REJECTED"&&eq(A.original_failure.record.source,inv.before));
 ok("observed stderr status not promoted",A.status==="MEASURED_ONE_BODY_REPAIR_SOURCE_ONLY_NATIVE_PENDING");
 return {schema:"P196_PHYSICAL_REPAIR_STATIC_CHECKS_V1",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks,execution:{source:0,type_driver:0,provider:0,original_endpoint:0}};
}