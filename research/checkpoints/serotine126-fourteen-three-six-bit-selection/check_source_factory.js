function checkFourteenThreeSix(I,H,parse){
 const checks=[],ck=(name,p)=>checks.push({name,pass:!!p}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const A=I.api,ds=parse(I.source),pub=ds.filter(d=>!d.private),ex=[...I.audit.matchAll(/^example\b/gm)];
 ck("paired_origins",A.source.commit===A.paired_source_commit&&A.audit.commit===A.paired_source_commit);
 for(const role of ["source","audit"])ck(role+"_pin",eq(H.pin(I[role]),{bytes:A[role].bytes,sha256:A[role].sha256,git_blob_sha1:A[role].git_blob_sha1}));
 ck("29_declarations",ds.length===29);
 ck("two_ordered_public_endpoints",eq(pub.map(d=>A.module+"."+d.name),A.endpoints));
 ck("22_literal_helpers",I.reuse.literal_helpers.length===22);
 for(const d of I.reuse.literal_helpers){
  const origin=I.donors.find(s=>s.commit===d.origin.commit&&s.path===d.origin.path);
  ck("literal_"+d.name,!!origin&&parse(origin.content).find(x=>x.name===d.name).raw===d.full_declaration&&ds.find(x=>x.name===d.name).raw===d.full_declaration);
  ck("literal_pin_"+d.name,eq(H.pin(d.full_declaration),{bytes:d.bytes,sha256:d.sha256,git_blob_sha1:d.git_blob_sha1}));
 }
 for(const d of I.donors)ck("donor_"+d.git_blob_sha1,H.pin(d.content).git_blob_sha1===d.git_blob_sha1&&H.pin(d.content).sha256===d.sha256);
 ck("whole_source_assembly",I.assembly.parts.map(p=>p.text).join("")===I.source);
 ck("assembly_part_pins",I.assembly.parts.every(p=>H.pin(p.text).git_blob_sha1===p.git_blob_sha1));
 ck("two_complete_examples",ex.length===2);
 pub.forEach((d,i)=>{
  const f=A.module+"."+d.name,raw=d.header.slice(("theorem "+d.name).length),ar=I.audit.slice(ex[i].index+7,I.audit.indexOf(":=",ex[i].index));
  ck("type_"+d.name,raw===ar&&raw===A.raw_public_types[f]&&ar===A.raw_expanded_types[f]&&raw.trim()===A.full_public_types[f]&&ar.trim()===A.full_expanded_types[f]);
  ck("full13_callers_"+d.name,A.explicit_argument_counts[f]===13&&I.audit.includes("exact "+f+" k W z t d hk hcanon hW hz ht h0 h1 h2"));
 });
 for(const x of I.adapters){
  let f=x.before;
  for(const [a,b] of x.pairs)f=f.replaceAll(a,b);
  ck("adapter_forward_"+x.name,f===x.after&&I.source.includes(x.after));
  ck("adapter_original_binding_"+x.name,I.donors.some(d=>d.content.includes(x.before)));
 }
 ck("three_direct_imports",eq(I.source.match(/^import .+$/gm),I.reuse.direct_imports.map(s=>"import "+s)));
 ck("four_old_import_closure",I.reuse.accepted_import_closure.length===4&&!I.reuse.direct_imports.some(s=>s.endsWith(".FourteenThreeEightBitSelection")));
 ck("global_exact_source",H.pin(I.global_source.content).git_blob_sha1===I.reuse.accepted_global.source.git_blob_sha1);
 ck("global_first_conjunct",I.source.includes("have hcap := hglobal.1")&&I.source.includes("(k-1) u L hprev hp0"));
 ck("accepted_twelve_source_pin",H.pin(I.twelve_source).sha256===I.reuse.accepted_provider.source.sha256);
 ck("accepted_twelve_original_pin",I.reuse.accepted_provider.original_native_record.source_sha256===I.reuse.accepted_provider.source.sha256&&I.reuse.accepted_provider.original_native_record.object.sha256==="102b3d849e1f18aac75840632672b592fe6acab41c4424229d09eab83263e0b1");
 ck("accepted_twelve_three_receipts",I.reuse.accepted_provider.original_native_record.stage_receipts.length===3&&I.reuse.accepted_provider.original_native_record.stage_receipts.every(r=>r.status==="PASS"));
 ck("accepted_twelve_full14_call",I.source.includes("(k-3) (W-1) b c u (by omega) hu hWu hb hc hbc hu0 hu1 hu2"));
 ck("source_only_donor_disclosed",I.reuse.literal_helpers.filter(d=>d.immediate_donor_native_status==="SOURCE_ONLY_NATIVE_PENDING").length===19);
 ck("three_boundary_checks",["W = 4","W = 5","W = 6","har.2.2.2.2 2","rw [hi] at hsh3"].every(s=>I.source.includes(s)));
 ck("selected_first_row",A.full_public_types[A.endpoints[0]].includes("[7,1,13]"));
 ck("selected_second_cuts",A.full_public_types[A.endpoints[0]].includes("[0,0,1,1]")&&A.full_public_types[A.endpoints[0]].includes("[0,1,1,0]"));
 ck("bits_and_width",A.full_public_types[A.endpoints[0]].includes("z = 0 ∧ t = 0 ∧ 7 ≤ W"));
 ck("separate_time_guards",A.full_public_types[A.endpoints[0]].includes("(hk : 3 ≤ k)")&&A.full_public_types[A.endpoints[1]].includes("(hk : 4 ≤ k)"));
 ck("three_and_four_full_joins",(A.full_public_types[A.endpoints[0]].match(/∀ i : Nat/g)||[]).length===3&&(A.full_public_types[A.endpoints[1]].match(/∀ i : Nat/g)||[]).length===4);
 ck("fourth_same_time",I.source.includes("have htime4 : (k-3)-1 = k-4 := by omega")&&I.source.includes("rw [htime4] at hv"));
 ck("residual_wrap_retained",A.full_public_types[A.endpoints[1]].includes("[6,3+5*b,9+5*e]")&&A.full_public_types[A.endpoints[1]].includes("e ≤ 1 ∧ b+e ≤ 1"));
 for(const role of ["source","audit"]){
  ck(role+"_two_prints",(I[role].match(/^#print axioms /gm)||[]).length===2&&A.endpoints.every(f=>I[role].includes("#print axioms "+f)));
  ck(role+"_print_inside",A.endpoints.every(f=>I[role].indexOf("#print axioms "+f)<I[role].indexOf("\nend "+A.module)));
  ck(role+"_options",["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"].every(s=>I[role].includes("set_option "+s)));
 }
 ck("no_admission",!(/\b(sorry|admit|native_decide|unsafe|axiom)\b/).test(I.source));
 ck("new_scalars_only",I.scalar.assignments===608&&I.scalar.antecedents===8&&I.scalar.failures.length===0&&I.reuse.repeated_old_scalar_assignments===0);
 ck("source_only_native_pending",A.native_acceptance===false&&I.reuse.native_acceptance===false);
 return {schema:"p196-fourteen-three-six-author-check-v1",checks_passed:checks.filter(c=>c.pass).length,checks_failed:checks.filter(c=>!c.pass).length,checks,native_acceptance:false,independent_source_review:"PENDING",scalar_diagnostic_reexecuted:false};
}
