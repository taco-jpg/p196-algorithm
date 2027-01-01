function checkLineageMeasuredRepair(i,H){
 const checks=[];const ck=(name,pass)=>checks.push({name,pass:!!pass});const eq=(a,b)=>H.canonical(a)===H.canonical(b),id=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
 const b=i.parent.raw,s=i.source.raw,v=i.inverse,a=i.api,o=i.old,d=i.driver.raw;
 for(const k of ["parent","source","driver","stdout","receipt_file","inverse_file","old_file","api_file"])ck("immutable "+k,eq(H.textPin(i[k].raw),id(i[k].pin)));
 ck("whole inverse before/after",v.before_utf8===b&&v.after_utf8===s);ck("inverse endpoint identities",eq(id(v.before),id(i.parent.pin))&&eq(id(v.after),id(i.source.pin)));
 const changed=["stock_lengths_length","rank_equal_step","push_stock_differences","block_prefix_differences","greatest_actual_stock_step"];
 ck("exact five body names",eq(v.regions.map(r=>r.declaration),changed));
 let x=b;for(let j=0;j<v.regions.length;j++){const r=v.regions[j],p=r.before_offset_utf16;ck("forward region "+j,x.slice(p,p+r.old_text.length)===r.old_text);x=x.slice(0,p)+r.new_text+x.slice(p+r.old_text.length);}ck("whole forward",x===s);
 for(let j=v.regions.length-1;j>=0;j--){const r=v.regions[j],p=r.before_offset_utf16;ck("reverse region "+j,x.slice(p,p+r.new_text.length)===r.new_text);x=x.slice(0,p)+r.old_text+x.slice(p+r.new_text.length);}ck("whole reverse",x===b);
 ck("API current source text/pin",a.whole_source_utf8===s&&eq(id(a.subject.source),id(i.source.pin)));ck("old API source full text",o.whole_source_utf8===b);
 ck("25 complete declarations",a.own_declarations.length===25&&o.own_declarations.length===25);
 let unchanged=0;for(let j=0;j<a.own_declarations.length;j++){
  const r=a.own_declarations[j],p=o.own_declarations[j];ck(r.name+" exact current extent",s.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);
  ck(r.name+" exact current owner",eq(id(r.source),id(i.source.pin)));ck(r.name+" unchanged header/type",r.name===p.name&&r.full_header===p.full_header&&r.full_type===p.full_type);
  ck(r.name+" header identity",eq(H.textPin(r.full_header),id(r.header_identity)));ck(r.name+" full declaration identity",eq(H.textPin(r.full_declaration),id(r.declaration_identity)));
  if(!changed.includes(r.name)){unchanged++;ck(r.name+" other body occurs literally before",b.includes(r.full_declaration));}
 }
 ck("20 full other declarations",unchanged===20);ck("same declaration order",eq([...s.matchAll(/^(?:private )?(?:noncomputable )?(?:def|theorem) ([^\s(:]+)/gm)].map(m=>m[1]),a.own_declarations.map(r=>r.name)));
 ck("unchanged lexical preamble",s.slice(0,s.indexOf("def stockLengths"))===b.slice(0,b.indexOf("def stockLengths")));
 ck("whole driver literal",d===a.complete_public_type_driver.whole_utf8&&d===o.complete_public_type_driver.whole_utf8);
 ck("unchanged driver pin",eq(id(a.subject.driver),id(i.driver.pin))&&eq(id(o.subject.driver),id(i.driver.pin)));ck("15 complete types",a.public_types.length===15);
 for(let j=0;j<a.public_types.length;j++){const r=a.public_types[j],p=o.public_types[j],decl=a.own_declarations[r.api_declaration_locator[1]];
  ck(r.name+" literal full type/example",r.full_type===p.full_type&&r.full_imported_example===p.full_imported_example&&r.full_header===p.full_header);
  ck(r.name+" exact current source/driver",eq(id(r.source),id(i.source.pin))&&eq(id(r.driver),id(i.driver.pin)));ck(r.name+" declared locator",decl.qualified_name===r.qualified_name&&decl.full_header===r.full_header);
  ck(r.name+" exact source header span",s.slice(r.source_header_start_utf16,r.source_header_end_utf16)===r.full_header);
  ck(r.name+" exact driver example span",d.slice(r.driver_start_utf16,r.driver_end_utf16)===r.full_imported_example);
  ck(r.name+" example/header hashes",eq(H.textPin(r.full_imported_example),id(r.example_identity))&&eq(H.textPin(r.full_header),id(r.header_identity)));
 }
 const labels=x=>[...x.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
 ck("eleven source audits literal",labels(s).length===11&&eq(labels(s),labels(b)));ck("eleven imported audits",labels(d).length===11);
 ck("qualified source/driver order",eq(labels(s).map(n=>n.startsWith(a.subject.namespace+".")?n:a.subject.namespace+"."+n),labels(d)));ck("ordered API audits literal",eq(a.ordered_audits,o.ordered_audits));
 ck("original rejection exact",i.receipt.status==="REJECTED"&&i.receipt.exit_code===1&&i.receipt.adoptable_object===false&&i.receipt.original_invocations===1);
 ck("original receipt source",eq(id(i.receipt.source),id(i.parent.pin)));ck("original stdout hash/bytes",i.receipt.stdout.bytes===i.stdout.pin.bytes&&i.receipt.stdout.sha256===i.stdout.pin.sha256);ck("original sorryAx retained",i.stdout.raw.includes("sorryAx"));
 ck("two exact standard contracts",i.standard.contracts.length===2&&i.standard.version==="v4.19.0");
 for(const r of i.standard.contracts){ck(r.qualified_name+" exact owner",eq(id(r.source),id(i.int_owner.pin)));ck(r.qualified_name+" complete official extent",i.int_owner.raw.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);ck(r.qualified_name+" whole declaration identity",eq(H.textPin(r.full_declaration),id(r.identity)));}
 const byName=n=>a.direct_defining_contracts.contracts.find(r=>r.name===n);
 for(const name of ["Fits","addLength","pushProfile","pushRun","normalize_rank_le","rank_eq_getD","profileBlock","blockFragments"]){const r=byName(name),owner=r.source.git_blob===i.fragments.pin.git_blob?i.fragments:i.physical;ck(name+" current defining owner",owner.pin.git_blob===r.source.git_blob);ck(name+" complete defining extent",owner.raw.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);}
 ck("eq_def already used by actual-qualified owner",i.fragments.raw.includes("rw [pushProfile.eq_def,if_pos ho]"));
 ck("length adapter already in actual30 qualified owner",i.accepted.raw.includes("have hAt (n : Nat) (hn : n=(targetMarked pattern center p).length)")&&i.accepted.raw.includes("exact hAt _ (by simp only [List.length_map])"));
 ck("Nat reserve assumption retained",a.own_declarations.find(r=>r.name==="block_prefix_differences").full_header===o.own_declarations.find(r=>r.name==="block_prefix_differences").full_header);
 ck("explicit subtraction bounds retained",s.includes("Int.ofNat_sub (show 2≤n from by omega)")&&s.includes("Int.ofNat_sub (show 1≤m from by omega)"));
 ck("actual30 reject authority",i.adoption.rejected_sources.some(r=>r.module===a.subject.module&&r.source.git_blob===i.parent.pin.git_blob&&r.status==="REJECTED"));
 ck("current proof/API remains native-pending",a.execution.lean===0||a.execution.source===0||a.status.includes("SOURCE"));
 ck("fresh source excluded from consumed IDs",!i.context.excluded_source_ids.includes(i.source.pin.git_blob)&&i.context.excluded_source_ids.includes(i.parent.pin.git_blob));
 return {schema:"P196_STOCK_LINEAGE_GUARD31_DELTA_SOURCE_TYPE_PEER_CHECKS_V1",comparisons:checks.length,findings:checks.filter(r=>!r.pass),checks,execution:{source:0,provider:0,driver:0,observer:0,original_endpoint:0,ref:0}};
}