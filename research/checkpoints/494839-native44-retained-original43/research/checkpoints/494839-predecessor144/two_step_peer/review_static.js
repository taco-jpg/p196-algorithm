function reviewTwoStep(input,H){
  const checks=[];const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);const check=(id,pass,evidence)=>{const r={id,pass:!!pass};if(evidence!==undefined)r.evidence=evidence;checks.push(r);};
  const parse=source=>{const m=[...source.matchAll(/^(?:(?:private|protected|noncomputable|partial|unsafe)\s+)*(theorem|def|abbrev|lemma|structure|inductive)\s+([A-Za-z0-9_'.]+)/gm)];return m.map((r,i)=>{const full=source.slice(r.index,i+1<m.length?m[i+1].index:source.length).split(/\n(?:\/--|\/-!|#print\b|end\b)/)[0].trim(),a=full.indexOf(":="),p=full.indexOf("\n  |");let type,body;if(r[1]==="inductive"||r[1]==="structure"){type=full;body=null;}else if(p>=0&&(a<0||p<a)){type=full.slice(0,p).trim();body=full.slice(p).trim();}else if(a>=0){type=full.slice(0,a).trim();body=full.slice(a+2).trim();}else{type=full;body="";}return {name:r[2],kind:r[1],full,type,body,full_pin:H.pin(full),type_pin:H.pin(type),body_pin:body===null?null:H.pin(body)};});};
  const imports=s=>[...s.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]),source=input.source.text,actual=parse(source);
  check("exact_subject_identity",eq(H.pin(source),input.source.pin)&&input.source.pin.git_blob==="773aaaefac7543bc6df6c8f78b7da8d25fbe35cc");
  check("exact_two_declarations",eq(actual.map(r=>[r.kind,r.name]),[["def","twoStepClaim"],["theorem","caps_two_step_tagged_tree_forward_mem"]]));
  check("one_exact_axiom_print",eq([...source.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(m=>m[1]),["caps_two_step_tagged_tree_forward_mem"]));
  check("explicit_required_namespaces",source.includes("open ExceptionalPrefix PrefixWindow45 JointChargeSupport ActualPrefixForward\nopen PrefixTreeMembership CarryTaggedPrefixTransport"));
  check("no_admission_or_native_evaluator",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(source));
  check("exact_direct_imports",eq(imports(source),["P196.W20ScalarT240.ClockZeroThreeRowBoundaryCompatibility","P196.W20ScalarT240.CarryTaggedPrefixTransport"]));
  check("identity_source_pin",eq(input.identity.value.source,input.source.pin));
  for(const [i,d]of actual.entries()){const a=input.identity.value.declarations[i];for(const field of ["name","kind","full","type","body","full_pin","type_pin","body_pin"])check("subject_"+d.name+"_"+field,eq(d[field],a?.[field]));}
  const called=[];let total=0;
  for(const group of input.api.value.records){
    const record=input.sources[group.source.git_blob];check("API_complete_source_"+group.module,!!record&&eq(H.pin(record.text),group.source),group.source);
    const declarations=record?parse(record.text):[];
    for(const d of group.declarations){total++;const candidates=declarations.filter(a=>a.name===d.name),a=candidates.find(a=>a.full===d.full);check("API_full_declaration_"+group.module+"."+d.name,!!a,{candidates:candidates.length,source:group.source});if(a)for(const field of ["kind","type","body","full_pin","type_pin","body_pin"])check("API_"+group.module+"."+d.name+"_"+field,eq(a[field],d[field]));called.push({module:group.module,source:group.source,independent:a??null,author:d});}
  }
  check("exact24_called_APIs",total===24);
  const definition=actual[0].full,proof=actual[1].full;
  const proofChecks=[
   ["universal_three_actual_carry_bits",definition.includes("∀ c d e : Fin 2,")],
   ["source_tag_is_first_carry",definition.includes("(selectRows c.val src0 src1).all")],
   ["first_generated_output_exact",definition.includes("let r := (partialRaw s q c.val).drop (advance s)")],
   ["second_generated_output_exact",definition.includes("let z := (partialRaw (s+1) r d.val).drop (advance (s+1))")],
   ["first_and_second_partial_edges_retained",definition.includes("partialEdgeB s q r c.val=true →\n        partialEdgeB (s+1) r z d.val=true →")],
   ["both_target_guards_retained",definition.includes("guardR r=true →\n        guardS z=true →")],
   ["clock_one_condition_on_actual_middle",definition.includes("ClockOneBoundaryCompatibility.boundaryCompatible\n          (s+1) r d.val e.val=true")],
   ["three_row_condition_uses_all_three",definition.includes("ClockZeroThreeRowBoundaryCompatibility.boundaryCompatible\n          s q r c.val d.val e.val=true")],
   ["target_tree_selected_by_following",definition.includes("PrefixTreeMembership.contains z (selectTree e.val dst0 dst1)=true")],
   ["single_whole_decide_implication",definition.includes("decide (\n        partialEdgeB")&&definition.endsWith(")=true")],
   ["phase_scope51_and_clockzero",actual[1].type.includes("(s : Nat) (hs : s≤51) (hclock : clock s=0)")],
   ["width_positive_prefix_and_bound",actual[1].type.includes("(k : Nat) (hk0 : 0<k) (hkw : k≤width)")],
   ["original_caps_and_three_bases",actual[1].type.includes("(hc : capsB width rows=true)")&&actual[1].type.includes("(hb : b=0 ∨ b=80 ∨ b=160)")],
   ["first_zero_advance_derived",proof.includes("have hodd : s%2≠0")&&proof.includes("simp [clock,heven] at hclock")&&proof.includes("have hnot4 : s%4≠0 := by omega")&&proof.includes("have hmove0 : advance s=0")],
   ["first_partial_edge_exact_actual",proof.includes("caps_window_partial_edge width rows hc b hb s (by omega) k hk0 hkw")&&proof.includes("simpa only [hmove0,Nat.sub_zero] using h")],
   ["second_partial_edge_at_most52",proof.includes("caps_window_partial_edge width rows hc b hb (s+1) (by omega) k hk0 hkw")],
   ["actual_first_output",proof.includes("ActualPrefixForward.partial_edge_forward s q r first edgeQR")],
   ["actual_second_output",proof.includes("ActualPrefixForward.partial_edge_forward (s+1) r z middle edgeRS")],
   ["phase53_final_time_bounded",proof.includes("have finalTime : b+(s+2)<240")&&proof.includes("rcases hb with rfl | rfl | rfl <;> omega")],
   ["final_bit_from_full_actual_edge",proof.includes("caps_edge\n      width rows hc (b+(s+2)) finalTime")&&proof.includes("have boundS : ∀ x∈rows.getD (b+(s+2)) [],x≤18")],
   ["final_norm_carry_uses_actual_suffix",proof.includes("((rows.getD (b+(s+2)) []).drop (k-advance (s+1))).reverse")&&proof.includes("(scalarCarry_le_one (b+(s+2)))")],
   ["no_phase53_window_call",!proof.includes("caps_window_partial_edge width rows hc b hb (s+2)")],
   ["offset_only_ports_and_clock",proof.includes("boundaryCompatible_offset\n    b (s+1) hb r middle following")&&proof.includes("boundaryCompatible_offset\n    b s hb q r first middle following")],
   ["first_Fin_witness_exact",proof.includes("let c : Fin 2 := ⟨first,Nat.lt_succ_of_le outputQR.1⟩")],
   ["middle_Fin_witness_exact",proof.includes("let d : Fin 2 := ⟨middle,Nat.lt_succ_of_le outputRS.1⟩")],
   ["following_Fin_witness_exact",proof.includes("let e : Fin 2 := ⟨following,Nat.lt_succ_of_le finalBound⟩")],
   ["generated_to_actual_equalities",proof.includes("have sameR : generatedR=r := outputQR.2.symm")&&proof.includes("have sameS : generatedS=z")&&proof.includes("exact outputRS.2.symm")],
   ["exact_selected_source_membership",proof.includes("(List.all_eq_true.mp (hstep c d e) q hsrc)")],
   ["final_sound_membership_not_assumed",proof.includes("PrefixTreeMembership.contains_mem z (selectTree following dst0 dst1)\n    (certificate edgeQR edgeRS hguardR hguardS compatOne compatThree)")],
   ["no_new_census_or_kernel_proof",!/\bdecide \+kernel\b|#eval|#reduce|native_decide/.test(source)]
  ];for(const [n,p]of proofChecks)check(n,p);
  const g=input.graph.value,basis=input.basis.value;
  check("graph_counts",eq(g.counts,{originals:86,new_sources:6,total:92}));
  check("all86_original_records_preserved",eq(g.original_records,basis.original_records));
  const nodes=[...g.original_records,...g.new_sources],map=new Map(nodes.map(n=>[n.module,n]));
  check("unique92_modules",nodes.length===92&&map.size===92);
  check("exact_graph_root",g.root==="P196.W20ScalarT240.TwoStepCarryTaggedPrefixTransport");
  const active=new Set,done=new Set,external=new Set,cycle=[];
  function visit(name){if(!map.has(name)){external.add(name);return;}if(active.has(name)){cycle.push(name);return;}if(done.has(name))return;active.add(name);for(const dep of map.get(name).imports)visit(dep);active.delete(name);done.add(name);}
  visit(g.root);check("graph_acyclic",cycle.length===0,cycle);check("all92_reachable",done.size===92,{reachable:done.size,external:[...external].sort()});
  const pos=new Map(g.topological_order.map((n,i)=>[n,i]));check("topological_set_exact",pos.size===92&&nodes.every(n=>pos.has(n.module)));
  for(const n of nodes)check("topological_import_order_"+n.module,n.imports.every(d=>!map.has(d)||pos.get(d)<pos.get(n.module)));
  for(const n of g.new_sources){const r=input.sources[n.source.git_blob];check("pending_source_full_identity_"+n.module,!!r&&eq(H.pin(r.text),n.source));check("pending_source_actual_imports_"+n.module,!!r&&eq(imports(r.text),n.imports));check("pending_source_not_invoked_"+n.module,n.status==="NOT_INVOKED");}
  const files=input.index.value.files;
  check("coherent19_indexed_paths",files.length===19&&new Set(files.map(f=>f.path)).size===19);
  for(const row of files){const r=input.files[row.git_blob];check("full_packet_file_"+row.path,!!r&&eq(H.pin(r.text),{git_blob:row.git_blob,bytes:row.bytes,sha256:row.sha256}),row);}
  check("manifest_exact18_siblings",eq(input.manifest.value.files,files.filter(r=>r.path!=="MANIFEST.json")));
  check("manifest_source_and_counts",eq(input.manifest.value.source,input.source.pin)&&input.manifest.value.counts.full_called_apis===24&&input.manifest.value.counts.declarations===2&&input.manifest.value.counts.prints===1);
  check("truthful_NOT_INVOKED",input.status.value.status==="NOT_INVOKED"&&input.status.value.subject_invocations===0&&input.status.value.model_calls===0&&input.status.value.original_payload_reads===0);
  return {schema:"p196-two-step-carry-tagged-independent-source-comparison-v1",status:checks.every(c=>c.pass)?"PASS_SOURCE_ONLY":"SOURCE_CHECK_FAILURE",checks,check_count:checks.length,failures:checks.filter(c=>!c.pass),source:input.source.pin,full_subject_declarations:actual,full_called_API_comparisons:called,graph:{pin:input.graph.pin,counts:g.counts,root:g.root,complete_original_records:g.original_records,new_sources:g.new_sources,topological_order:g.topological_order,reachable:[...done],external:[...external].sort(),preserved_basis:input.basis.pin},packet:{index:input.index.pin,manifest:input.manifest.pin,files},execution:{source_invocations:0,Lean_invocations:0,model_calls:0,selector_calls:0,original_payload_reads:0},qualification:"Complete subject/types/proofs and called original API source reviewed. Text/metadata utility only; no source, model, selector, or kernel execution. Existing dependency qualification remains distinct from all six pending source statuses."};
}