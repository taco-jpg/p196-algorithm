export function verifySingleStockNative2Repair(input, hash) {
  const {refs,texts}=input, out=[], findings=[];
  const read=k=>texts[refs[k].git_blob];
  const doc=k=>JSON.parse(read(k));
  const canonical=x=>Array.isArray(x)?x.map(canonical):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x;
  const same=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
  const check=(id,ok,detail={})=>{const row={id,pass:!!ok,...detail};out.push(row);if(!ok)findings.push(row);};
  for(const [k,p] of Object.entries(refs)) check("whole:"+k,same(hash(read(k)),p));
  const a=doc("old_API"),d=doc("declarations"),t=doc("types"),c=doc("closure"),oldc=doc("old_closure");
  const old=read("old_source"),cur=read("source"),driver=read("driver"),inv=doc("source_inverse"),batch=doc("native2_batch");
  check("old_API_subject",same(a.subject.source,refs.old_source)&&same(a.subject.driver,refs.driver));
  check("inverse_before",inv.before.whole_source_utf8===old&&same(inv.before.source,refs.old_source));
  check("inverse_after",inv.after.whole_source_utf8===cur&&same(inv.after.source,refs.source));
  check("exact_two_regions",inv.regions.length===2);
  let forward=old;for(const [i,r]of inv.regions.entries()){check("forward_region:"+i,forward.slice(r.offset_utf16_sequential,r.offset_utf16_sequential+r.old.length)===r.old);forward=forward.slice(0,r.offset_utf16_sequential)+r.new+forward.slice(r.offset_utf16_sequential+r.old.length);}
  check("forward_complete",forward===cur);
  let back=cur;for(const [i,r]of [...inv.regions].reverse().entries()){check("inverse_region:"+i,back.slice(r.offset_utf16_sequential,r.offset_utf16_sequential+r.new.length)===r.new);back=back.slice(0,r.offset_utf16_sequential)+r.old+back.slice(r.offset_utf16_sequential+r.new.length);}
  check("inverse_complete",back===old);
  check("empty_option_split",cur.includes("| nil => cases o <;> exact Nat.zero_le _"));
  check("integer_constructor_normalization",cur.includes("change Int.ofNat xs.sum + Int.ofNat (profileGrowthCount c p/2) =\n      Int.ofNat xs.sum + cycleStockShift c p 0 at h"));
  check("failed_rewrite_removed",!cur.includes("hMass,Int.ofNat_add] at h"));
  const add=a.standard_library_reuse.contracts.find(x=>x.qualified_name==="Int.ofNat_add");
  check("exact_official_addition",read("std_int").slice(add.source_start_utf16,add.source_end_utf16)===add.full_declaration);
  check("official_definitional_basis",add.full_declaration.endsWith(":= rfl"));
  check("eleven_declarations",d.declarations.length===11);
  check("five_private_helpers",d.declarations.filter(x=>x.private).length===5);
  const changed=[];
  for(const [i,r]of d.declarations.entries()){
    const p=a.own_declarations[i];
    check("declaration_order:"+i,r.name===p.name&&r.qualified_name===p.qualified_name);
    check("header_literal:"+i,r.full_header===p.full_header);
    check("source_owner:"+i,same(r.source,refs.source));
    check("declaration_extent:"+i,cur.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);
    check("header_identity:"+i,same(hash(r.full_header),r.header_identity));
    check("declaration_identity:"+i,same(hash(r.full_declaration),r.declaration_identity));
    check("visibility_literal:"+i,r.private===p.private&&r.visibility===p.visibility);
    if(r.full_declaration!==p.full_declaration)changed.push(r.name);
  }
  check("only_two_named_bodies",same(changed,["stock_lengths_length_le_rank","supplied_single_stock_period_growth"]));
  check("six_full_types",t.types.length===6);
  check("complete_driver_literal",t.full_driver_utf8===driver&&a.complete_public_type_driver.full_driver_utf8===driver);
  check("six_audits_literal",t.ordered_audits.length===6&&same(t.ordered_audits,a.ordered_audits));
  for(const [i,r]of t.types.entries()){
    const p=a.public_types[i],own=d.declarations.find(x=>x.name===r.name);
    check("type_order:"+i,r.qualified_name===p.qualified_name);
    for(const k of ["complete_header","full_type","complete_type","full_example","full_imported_example"])check(k+":"+i,r[k]===p[k]);
    check("type_source_owner:"+i,same(r.source,refs.source));
    check("type_owner_extents:"+i,r.source_start_utf16===own.source_start_utf16&&r.source_end_utf16===own.source_end_utf16);
    check("driver_extent:"+i,driver.slice(r.driver_start_utf16,r.driver_end_utf16)===r.full_example);
    check("example_identity:"+i,same(hash(r.full_example),r.example_identity));
  }
  check("closure_size",c.modules.length===76&&c.edges.length===112);
  check("closure_order_literal",same(c.topological_order,oldc.topological_order));
  check("closure_edges_literal",same(c.edges,oldc.edges));
  check("historical_provider_authority_literal",same(c.current_authority,oldc.current_authority));
  check("historical_provider_counts_literal",same(c.counts,oldc.counts));
  for(const [i,r]of c.modules.entries()){
    const p=oldc.modules[i];
    if(r.module===a.subject.module)check("own_closure:"+i,same({...r,source:p.source},p)&&same(r.source,refs.source));
    else check("parent_closure_literal:"+i,same(r,p));
  }
  const actual=batch.results.find(x=>x.module===a.subject.module);
  check("measured_rejected_subject",actual.status==="REJECTED"&&same(actual.source,refs.old_source));
  check("measured_exit_one",actual.original.exit_code===1&&actual.original.original_invocations===1);
  check("measured_stdout",actual.original.stdout.bytes===refs.stdout.bytes&&actual.original.stdout.sha256===refs.stdout.sha256);
  check("old_driver_not_invoked",!actual.imported_type_audit&&!batch.type_results.some(x=>same(x.source,refs.driver)));
  check("short_run_uninvoked",batch.uninvoked.length===1&&batch.uninvoked[0].module==="P196.CarrySwitchOriginalShortRunObstruction"&&batch.uninvoked[0].compiler_invocations===0);
  check("three_other_passes",batch.results.filter(x=>x.status==="PASS").length===3&&batch.type_results.reduce((s,x)=>s+x.public_type_count,0)===7);
  check("fresh_source_not_entered",!batch.results.some(x=>x.source.git_blob===refs.source.git_blob));
  check("source_public_audit_order",same([...cur.matchAll(/^#print axioms (.+)$/gm)].map(m=>a.subject.namespace+"."+m[1]),a.ordered_audits));
  check("fresh_imports_literal",same([...cur.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[...old.matchAll(/^import (.+)$/gm)].map(x=>x[1])));
  return {schema:"P196_SINGLE_STOCK_NATIVE2_MEASURED_REPAIR_STATIC_CHECKS_V1",comparisons:out.length,findings,checks:out,execution:{Lean:0,native:0,source:0,driver:0,endpoints:0,refs:0}};
}
