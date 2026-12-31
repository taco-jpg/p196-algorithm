function verifyRepairs64(input, H) {
  const a=input.api,v=input.inverse, checks=[];
  const ck=(name,condition,detail=null)=>checks.push({name,ok:!!condition,...(detail===null?{}:{detail})});
  const pin=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
  const lines=(s,prefix)=>s.split("\n").filter(x=>x.startsWith(prefix));
  const tokens=s=>s.replace(/\s+/g,"");
  ck("two_assigned_subjects_only",H.equal(a.subjects.map(x=>x.original64_index),[42,64]));
  ck("three_exact_repair_regions",v.records.reduce((n,r)=>n+r.operations.length,0)===3);
  let unchangedDecl=0,unchangedHeaders=0,equivalentHeaders=0,changedProofs=0;
  for(const s of a.subjects){
    const label=`source${s.original64_index}`,r=v.records.find(x=>x.original64_index===s.original64_index);
    ck(label+".before_identity",H.equal(H.textPin(s.full_original_source),s.original_failed_source));
    ck(label+".after_identity",H.equal(H.textPin(s.full_source),s.source));
    ck(label+".fresh_identity",s.source.git_blob!==s.original_failed_source.git_blob);
    ck(label+".inverse_full_before",r.full_before===s.full_original_source);
    ck(label+".inverse_full_after",r.full_after===s.full_source);
    ck(label+".inverse_pins",H.equal(r.before,s.original_failed_source)&&H.equal(r.after,s.source));
    let current=r.full_before;
    for(let i=0;i<r.operations.length;i++){
      const op=r.operations[i],at=op.sequential_start_utf16;
      ck(label+`.operation${i}.before_whole`,H.equal(H.textPin(current),op.whole_before));
      ck(label+`.operation${i}.before_region`,current.slice(at,at+op.before.length)===op.before);
      ck(label+`.operation${i}.byte_offset`,H.textPin(current.slice(0,at)).bytes===op.sequential_start_utf8);
      ck(label+`.operation${i}.before_region_pin`,H.equal(H.textPin(op.before),op.before_region_identity));
      ck(label+`.operation${i}.after_region_pin`,H.equal(H.textPin(op.after),op.after_region_identity));
      current=current.slice(0,at)+op.after+current.slice(at+op.before.length);
      ck(label+`.operation${i}.after_whole`,H.equal(H.textPin(current),op.whole_after));
    }
    ck(label+".whole_forward",current===s.full_source);
    for(const op of [...r.operations].reverse()){
      const at=op.sequential_start_utf16;
      ck(label+".reverse_region."+op.name,current.slice(at,at+op.after.length)===op.after);
      current=current.slice(0,at)+op.before+current.slice(at+op.after.length);
    }
    ck(label+".whole_inverse",current===s.full_original_source);
    ck(label+".imports_preserved",H.equal(lines(s.full_source,"import "),lines(s.full_original_source,"import ")));
    ck(label+".options_preserved",H.equal(lines(s.full_source,"set_option "),lines(s.full_original_source,"set_option ")));
    ck(label+".audits_preserved",H.equal(lines(s.full_source,"#print axioms "),s.literal_ordered_audits)&&H.equal(lines(s.full_source,"#print axioms "),lines(s.full_original_source,"#print axioms ")));
    ck(label+".no_added_holes",!/\b(?:sorry|admit|axiom|unsafe)\b/.test(s.full_source));
    ck(label+".no_evaluation_command",!/^#(?:eval|reduce|guard_msgs)/m.test(s.full_source));
    ck(label+".declaration_name_order_preserved",H.equal(s.contracts.map(x=>x.name),s.full_source.match(/^(?:private )?(?:theorem|def|abbrev|structure)\s+[^\s(:]+/gm).map(x=>x.split(/\s+/).pop())));
    for(const d of s.contracts){
      const p=label+"."+d.name;
      ck(p+".full_before_present",s.full_original_source.includes(d.before_full_declaration));
      ck(p+".full_after_at_offset",s.full_source.slice(d.source_start_utf16,d.source_start_utf16+d.full_declaration.length)===d.full_declaration);
      ck(p+".current_source_identity",H.equal(d.source,s.source));
      ck(p+".previous_source_identity",H.equal(d.before_source,s.original_failed_source));
      ck(p+".current_declaration_identity",H.equal(H.textPin(d.full_declaration),pin(d.declaration_identity)));
      ck(p+".complete_type_prefix",d.full_declaration.startsWith(d.full_type)&&d.before_full_declaration.startsWith(d.before_full_type));
      ck(p+".type_tokens_unchanged",tokens(d.full_type)===tokens(d.before_full_type));
      if(d.full_type===d.before_full_type)unchangedHeaders++;
      if(tokens(d.full_type)===tokens(d.before_full_type))equivalentHeaders++;
      if(d.full_declaration===d.before_full_declaration)unchangedDecl++;
      const changed=r.operations.find(x=>x.name===d.name);
      if(!changed)ck(p+".entire_unaffected_declaration_exact",d.full_declaration===d.before_full_declaration);
      if(d.kind==="theorem"){
        const b=d.before_full_declaration.slice(d.before_full_type.length),n=d.full_declaration.slice(d.full_type.length);
        if(b!==n)changedProofs++;
        if(d.name!=="eighth66_values")ck(p+".proof_body_exact",b===n);
      }
    }
    const receipt=s.receipt.data,consumed=s.consumption.data;
    ck(label+".receipt_raw_identity",H.equal(H.textPin(s.receipt.full_raw),s.receipt.pin));
    ck(label+".receipt_parse",H.equal(JSON.parse(s.receipt.full_raw),receipt));
    ck(label+".receipt_original_source",H.equal(receipt.source,s.original_failed_source)&&receipt.module===s.module);
    ck(label+".receipt_rejected_once",receipt.status==="REJECTED"&&receipt.exit_code===1&&receipt.original_invocations===1&&receipt.adoptable_object===false);
    ck(label+".receipt_zero_provider_calls",receipt.accepted_provider_invocations===0);
    ck(label+".original_limits_exact",H.equal(receipt.limits,{address_space_bytes:6442450944,jobs:1,timeout_seconds:1200}));
    ck(label+".stdout_identity",H.equal(H.textPin(s.stdout.raw),s.stdout.pin));
    ck(label+".stdout_receipt_hash",s.stdout.pin.bytes===receipt.stdout.bytes&&s.stdout.pin.sha256===receipt.stdout.sha256);
    ck(label+".empty_stderr",s.stderr.raw===""&&H.equal(H.textPin(""),s.stderr.pin)&&receipt.stderr.bytes===0&&receipt.stderr.sha256===s.stderr.pin.sha256);
    ck(label+".consumed_raw_identity",H.equal(H.textPin(s.consumption.full_raw),s.consumption.pin));
    ck(label+".consumed_parse",H.equal(JSON.parse(s.consumption.full_raw),consumed));
    ck(label+".consumed_before_entry",consumed.status==="CONSUMED_BEFORE_PROCESS_ENTRY"&&consumed.reentry_allowed===false&&consumed.unknown_outcome_requires_preservation===true);
    ck(label+".consumed_original_source",H.equal(consumed.target.source,s.original_failed_source)&&consumed.target.index===s.original64_index&&consumed.target.module===s.module);
    ck(label+".consumed_audits",H.equal(consumed.target.audits,s.expected_printed_names));
    ck(label+".batch_exact_receipt",H.equal(s.historical_batch_row,receipt));
    const expected={"SOURCE.lean.txt":s.original_failed_source,"RECEIPT.json":s.receipt.pin,"SOURCE_CONSUMED.json":s.consumption.pin,"STDOUT.txt":s.stdout.pin,"STDERR.txt":s.stderr.pin};
    for(const [suffix,p] of Object.entries(expected)){
      const m=a.original_evidence.critical_members.find(x=>x.name===`source_${s.original64_index}/${suffix}`);
      ck(label+".manifest_member."+suffix,!!m&&H.equal(pin(m),p)&&m.is_directory===false);
    }
  }
  ck("51_literal_headers",unchangedHeaders===51);
  ck("52_token_equivalent_headers",equivalentHeaders===52);
  ck("49_whole_unchanged_declarations",unchangedDecl===49);
  ck("one_measured_changed_proof_body",changedProofs===1);
  const s42=a.subjects.find(x=>x.original64_index===42),s64=a.subjects.find(x=>x.original64_index===64);
  ck("source42.exact_measured_image",s42.stdout.raw.includes("image : 8 = (t + 0) % 10 + 1")&&s42.stdout.raw.includes(":64:10: error: tactic 'rewrite' failed"));
  ck("source42.normalization_then_residue_rewrite",s42.full_source.includes("      simp only [Nat.add_zero] at image\n      have small : t<10 := by omega\n      rw [Nat.mod_eq_of_lt small] at image"));
  ck("source42.only_one_error_location",s42.stdout.raw.split("\n").filter(x=>x.includes(": error:")).length===1);
  const r64=v.records.find(x=>x.original64_index===64),fields=r64.operations.find(x=>x.name==="Trace");
  const oldNames=fields.before.trimEnd().split("\n").flatMap(x=>x.trim().split(" : ")[0].split(" "));
  const newFields=fields.after.trimEnd().split("\n").map(x=>x.trim().split(" : "));
  ck("source64.same29_ordered_nat_fields",newFields.length===29&&newFields.every(x=>x.length===2&&x[1]==="Nat")&&H.equal(newFields.map(x=>x[0]),oldNames));
  ck("source64.distinct_field_names",new Set(oldNames).size===29);
  const record=r64.operations.find(x=>x.name==="selected_of_equations");
  ck("source64.conclusion_record_tokens_exact",tokens(record.before)===tokens(record.after));
  ck("source64.record_continuations_aligned",record.after.split("\n").slice(1).every(x=>x.length-x.trimStart().length===14));
  const assignments=[...record.after.matchAll(/([A-Za-z][A-Za-z0-9]*)\s*:=\s*([^,}\n]+)/g)].filter(x=>x[1]!=="by");
  ck("source64.all29_record_assignments",assignments.length===29&&H.equal(assignments.map(x=>x[1]),oldNames));
  ck("source64.logged_binder_failures",s64.stdout.raw.split("\n").filter(x=>x.includes("failed to infer binder type")).length===25);
  ck("source64.logged_trace_cascades",s64.stdout.raw.split("\n").filter(x=>x.includes("unknown identifier 'Trace'")).length===3);
  ck("source64.logged_record_syntax",s64.stdout.raw.includes(":149:75: error: unexpected identifier; expected '}'"));
  ck("source64.certificate_body_exact",s64.contracts.find(x=>x.name==="fourteen_certificate").whole_declaration_literal_unchanged);
  const all=new Map([...a.whole_external_sources,...a.subjects.map(x=>({module:x.module,source:x.source,imports:x.imports,full_source:x.full_source}))].map(x=>[x.module,x]));
  const order=new Map(a.current_boundary.topological_modules.map((x,i)=>[x,i]));
  ck("19_total_module_bodies",all.size===19);
  for(const n of a.current_boundary.nodes){
    const body=all.get(n.module);
    ck(n.module+".whole_body_pin",!!body&&H.equal(H.textPin(body.full_source),n.source)&&H.equal(body.source,n.source));
    ck(n.module+".literal_imports",!!body&&H.equal(body.imports,lines(body.full_source,"import ").map(x=>x.slice(7)))&&H.equal(n.imports,body.imports));
    for(const d of n.imports)if(d.startsWith("P196.")){
      ck(n.module+".dependency_present."+d,all.has(d));
      ck(n.module+".topological_order."+d,order.get(d)<order.get(n.module));
    }
  }
  for(const d of a.direct_supplier_contracts){
    const body=all.get(d.module);
    ck(d.qualified_name+".retained_direct_full_body",!!body&&body.full_source.includes(d.full_declaration));
    ck(d.qualified_name+".retained_direct_source",!!body&&H.equal(body.source,d.source));
    ck(d.qualified_name+".retained_direct_complete_type",d.full_declaration.startsWith(d.full_type));
  }
  ck("canonical_baseline_qualification",a.current_boundary.canonical.registry.git_blob==="6d8c7a26a398814bc7a44013688b59583fd61bf7"&&a.current_boundary.canonical.consumed.git_blob==="158850b76bffd6fe59bd920059f896f363f5940b");
  ck("four_reported_pass_suppliers_not_promoted",a.current_boundary.nodes.filter(x=>x.current.status==="ORIGINAL64_REPORTED_PASS_RECEIPT_QUALIFICATION_PENDING").length===4);
  ck("13_accepted_external_providers",a.current_boundary.nodes.filter(x=>x.current.status==="ACCEPTED1073_RESTORE_ONLY").length===13);
  ck("no_source_execution",Object.values(a.execution).every(x=>x===false));
  return {schema:"P196_NATIVE64_REPAIRS42_64_AUTHOR_STATIC_CHECKS_V1",checks,counts:{total:checks.length,failures:checks.filter(x=>!x.ok).length,unchanged_headers:unchangedHeaders,token_equivalent_headers:equivalentHeaders,unchanged_declarations:unchangedDecl,changed_proof_bodies:changedProofs},qualification:"Author static source/metadata comparisons only; no Lean, finite certificate, provider, controller or native evaluation."};
}
