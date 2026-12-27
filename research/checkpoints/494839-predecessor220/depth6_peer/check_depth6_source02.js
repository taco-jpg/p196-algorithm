function checkDepth6Source(bundle,H) {
  const checks=[];
  const ck=(id,pass,detail=null)=>{checks.push({id,pass:!!pass,detail});if(!pass)throw Object.assign(new Error(id),{checks});};
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const pinEq=(a,b)=>a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
  const api=bundle.api, sources=new Map(bundle.sources.map(s=>[s.pin.git_blob,s]));
  const own=new Map(api.own.map(r=>[r.name,r])),called=new Map(api.called.map(r=>[r.qualified_name,r]));
  const fixed={Support:["4d06117f456a41221d915c4bf5186c3519e4f28d",6494],Defs:["cf22cacde72c8ccbaa4a9e5894f9739dfc97961f",6095],Consumer:["b467a097d4e9c33eacedd224f28217baee84a664",12460]};
  for(const [key,[blob,bytes]] of Object.entries(fixed)){const s=bundle.subjects[key];ck("fixed:"+key,s.pin.git_blob===blob&&s.pin.bytes===bytes&&pinEq(H.pin(s.text),s.pin));}
  ck("own20",api.own.length===20);
  ck("called40",api.called.length===40);
  ck("prints11",api.counts.prints===11);
  for(const s of bundle.sources)ck("whole_source:"+s.module,pinEq(H.pin(s.text),s.pin));
  for(const r of [...api.own,...api.called]){
    const s=sources.get(r.source.git_blob);ck("record_source:"+r.qualified_name,!!s&&r.source_file===s.path);
    ck("reconstruction:"+r.qualified_name,r.type+r.separator+r.body===r.full);
    ck("full_pin:"+r.qualified_name,pinEq(H.pin(r.full),r.full_pin));
    ck("type_pin:"+r.qualified_name,pinEq(H.pin(r.type),r.type_pin));
    ck("body_pin:"+r.qualified_name,pinEq(H.pin(r.body),r.body_pin));
    const bytes=H.utf8(s.text),frag=H.utf8(r.full),span=bytes.slice(r.span.start_byte,r.span.end_byte);
    ck("source_span:"+r.qualified_name,span.length===frag.length&&span.every((b,i)=>b===frag[i]));
  }
  for(const [key,s]of Object.entries(bundle.subjects)){
    const actual=[...s.text.matchAll(/^(?:private )?(?:def|theorem|structure) ([A-Za-z0-9_]+)/gm)].map(m=>m[1]);
    const rec=api.own.filter(r=>r.source.git_blob===s.pin.git_blob);
    ck("whole_declaration_inventory:"+key,eq(actual,rec.map(r=>r.name)));
    const ps=[...s.text.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]);
    ck("whole_print_inventory:"+key,ps.every(p=>rec.some(r=>r.name===p&&r.kind==="theorem")));
    ck("no_admission:"+key,!/\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|constant|opaque)\s/m.test(s.text));
    ck("closed_namespace:"+key,s.text.includes("namespace W20ScalarT240.Terminal22Selected16Remaining7Depth6")&&s.text.includes("end W20ScalarT240.Terminal22Selected16Remaining7Depth6"));
  }
  const known=new Map(bundle.baseNative.rows.map(r=>[r.module,r.imports]));
  for(const s of bundle.sources)known.set(s.module,[...s.text.matchAll(/^import (\S+)$/gm)].map(m=>m[1]));
  const visiting=new Set(),seen=new Set(),order=[];
  function visit(m){if(m==="Std"||seen.has(m))return;ck("import_available:"+m,known.has(m));ck("acyclic:"+m,!visiting.has(m));visiting.add(m);for(const x of known.get(m))visit(x);visiting.delete(m);seen.add(m);order.push(m);}
  visit("P196.W20ScalarT240.Terminal22Selected16Remaining7Depth6Consumer");
  const carryOwn=new Map(bundle.carryApi.own.map(r=>[r.name,r]));
  ck("high_step_exact_retained_identity_copy",own.get("high_step").full===carryOwn.get("high_step").full);
  ck("H5_definition",own.get("inward5Of6").body.trim()==="(q.getD 5 0 + c) / 10");
  ck("H3_definition",own.get("depth3Of6").body.trim()==="depth3Of5 (q.take 5) (inward5Of6 q c)");
  ck("source_guard_definition",own.get("sourceInlet6B").body.trim()==="sourceInlet53B (q.take 5) (inward5Of6 q c)");
  ck("range19_definition",own.get("extensions6").body.trim()==="srcs.flatMap fun q => (List.range 19).map fun x => q ++ [x]");
  ck("carry_equality_same_row",own.get("caps_inward5Of6_eq").type.includes("inward5Of6 ((rows.getD t []).take 6)")&&own.get("caps_inward5Of6_eq").type.includes("(highCarry t (rows.getD t []) 6) =")&&own.get("caps_inward5Of6_eq").type.includes("highCarry t (rows.getD t []) 5"));
  ck("carry_equality_derivation",own.get("caps_inward5Of6_eq").body.includes("high_step t (rows.getD t []) 5")&&own.get("caps_inward5Of6_eq").body.includes("(by decide : 5 < 6)"));
  ck("H3_uses_H5_supplier",own.get("caps_depth3Of6_eq").body.includes("caps_inward5Of6_eq width rows hc t ht hw6")&&own.get("caps_depth3Of6_eq").body.includes("caps_depth3Of5_eq width rows hc t ht (by omega)"));
  for(const name of ["caps_history55_six","caps_history56_six"]){
    const r=own.get(name),phase=name.includes("55")?55:56;
    ck("history_same_original_context:"+phase,r.type.includes("((rows.getD (b+53) []).take 6).getD 2 0")&&r.type.includes("(highCarry (b+53) (rows.getD (b+53) []) 6)")&&r.type.includes("(highCarry (b+"+phase+") (rows.getD (b+"+phase+") []) 6)"));
    ck("history_exact_supplier_projection:"+phase,r.body.includes("caps_history_at_base width rows hc b hb (by omega)")&&r.body.includes(phase===55?").2.2.1":").2.2.2"));
  }
  const ext=own.get("caps_extension6_mem");
  ck("extension_entry_same_row",ext.type.includes("(hentry : (rows.getD t []).take 5 ∈ srcs)")&&ext.type.includes("(rows.getD t []).take 6 ∈ extensions6 srcs"));
  ck("extension_bounds_from_actual_edge",ext.body.includes("List.all_eq_true.mp hall.2 t (List.mem_range.mpr ht)")&&ext.body.includes("Q.all (fun x => decide (x ≤ 18)) = true"));
  ck("extension_hbound_nested_projection",ext.body.includes("⟨⟨⟨⟨⟨⟨⟨_hw, _hs⟩, _hd⟩, hb⟩, _hdb⟩, _hlo⟩, _hhi⟩, _hout⟩")&&ext.body.includes("exact hb"));
  ck("sixth_actual_element",ext.body.includes("have hmem : Q.getD 5 0 ∈ Q")&&ext.body.includes("List.mem_of_mem_take")&&ext.body.includes("List.mem_range.mpr (by omega), htake.symm"));
  ck("take_six_identity",own.get("take_six_append").type.includes("Q.take 6 = Q.take 5 ++ [Q.getD 5 0]")&&own.get("take_six_append").body.includes("| cons f Q => rfl"));
  const defs=bundle.subjects.Defs.text;
  const norm6=s=>s.replaceAll("windowAllowed6","windowAllowed").replaceAll("windowClaim6","windowClaim").replaceAll("window_members6","window_members").replaceAll("depth3Of6","depth3Of5").replaceAll("sourceInlet6B","sourceInlet53B");
  const prior=new Map(bundle.previousOwn.map(r=>[r.name,r]));
  for(const [now,old]of [["windowAllowed6","windowAllowed"],["windowClaim6","windowClaim"],["window_members6","window_members"]])ck("window_exact_structural_adaptation:"+now,norm6(own.get(now).full)===prior.get(old).full);
  let window=norm6(own.get("caps_window57_mem6").full).replaceAll("caps_window57_mem6","caps_window57_mem").replaceAll("caps_sourceInlet6B","caps_sourceInlet53B").replaceAll("caps_history55_six","caps_history55B").replaceAll("caps_history56_six","caps_history56B").replaceAll("hw6","hw5").replace(/\b5\b/g,"4").replace(/\b6\b/g,"5");
  ck("actual_window_exact_depth_successor",window===prior.get("caps_window57_mem").full);
  const h6=[...defs.matchAll(/highCarry \(b\+(53|54|55|56)\) \(rows\.getD \(b\+\1\) \[\]\) ([0-9]+)/g)].map(m=>({phase:Number(m[1]),depth:Number(m[2])}));
  ck("all8_actual_depth6_occurrences",h6.length===8&&h6.every(x=>x.depth===6)&&[53,54,55,56].every(s=>h6.filter(x=>x.phase===s).length===2));
  ck("all4_inlets_universal",own.get("windowClaim6").body.includes("∀ c53 c54 c55 c56 : Fin 2,"));
  const wa=own.get("windowAllowed6").body;
  ck("history55_before_step55",wa.indexOf("history55B z u")<wa.indexOf("partialEdgeB 55"));
  ck("history56_before_crop",wa.indexOf("history56B z u")<wa.indexOf("partialEdgeB 56"));
  ck("source_context_from_actual53",wa.includes("let z := q.getD 2 0")&&wa.includes("let u := depth3Of6 q c53"));
  ck("source53_guard_present",wa.includes("sourceInlet6B q c53 &&"));
  for(let s=53;s<=56;s++)ck("full_early_edge:"+s,wa.includes("partialEdgeB "+s+" ")&&wa.includes("LatePrefixTransport.headGuard "+(s+1)));
  const cert=own.get("Certificate6");
  ck("certificate_window_explicit",cert.body.includes("firstWindow : windowClaim6 srcs (forests 57)"));
  ck("certificate_all16_later_steps",cert.body.includes("∀ s : Nat, 57 ≤ s → s ≤ 72 →")&&cert.body.includes("forestStepClaim s (forestMembers (forests s)) (forests (s+1))")&&cert.body.includes("(LatePrefixTransport.headGuard (s+1))"));
  const ep=own.get("caps_endpoint73"), blocks=[...ep.body.matchAll(/  have h([0-9]+) :(?!=)([\s\S]*?)(?=\n  have h[0-9]+ :|\n  exact h73)/g)];
  ck("16_actual_later_blocks",blocks.length===16);
  for(let s=57;s<=72;s++){
    const t=s+1,b=blocks.find(m=>Number(m[1])===t),k=6-Math.floor((s-53)/4),next=6-Math.floor((t-53)/4);
    ck("depth_positive_and_width:"+s,k>0&&k<=6&&next>0&&next<=6);
    ck("actual_target_depth:"+t,!!b&&b[2].startsWith(" (rows.getD (b+"+t+") []).take "+next+" ∈ forestMembers (cert.forests "+t+") := by"));
    ck("actual_forward_application:"+s,b[2].includes("\n      "+s+" (by decide) (by decide) "+k+" (by decide) (by omega)"));
    ck("actual_source_destination_forests:"+s,b[2].includes("(forestMembers (cert.forests "+s+")) (forestMembers (cert.forests "+t+"))"));
    ck("actual_source_membership:"+s,b[2].includes("(LatePrefixTransport.headGuard "+t+") h"+s));
    ck("target_guard_exact_depth:"+s,b[2].includes("\n        "+t+" (by decide) (by decide) "+next+" (by decide))"));
    ck("full_forest_step_supplier:"+s,b[2].includes("(forest_step_members "+s+" (forestMembers (cert.forests "+s+")) (cert.forests "+t+")"));
    ck("certificate_index_exact:"+s,b[2].includes("(cert.nextSteps "+s+" (by decide) (by decide))"));
    ck("actual_caps_range:"+s,53<=s&&s<=78&&54<=t&&t<=79&&160+t<240);
  }
  ck("endpoint73_take1",ep.type.includes("(rows.getD (b+73) []).take 1 ∈ forestMembers (cert.forests 73)"));
  ck("empty_is_explicit",own.get("caps_empty73_excluded").type.includes("(hempty : forestMembers (cert.forests 73) = [])"));
  ck("extension_empty_explicit",own.get("caps_extensions6_empty73_excluded").type.includes("(cert : Certificate6 (extensions6 srcs))")&&own.get("caps_extensions6_empty73_excluded").type.includes("(hempty : forestMembers (cert.forests 73) = [])"));
  ck("extension_actual_instantiation",own.get("caps_extensions6_empty73_excluded").body.includes("caps_extension6_mem srcs width rows hc (b+53) (by omega) hw6 hentry"));
  for(const name of ["caps_window57_mem6","caps_endpoint73","caps_empty73_excluded","caps_extensions6_empty73_excluded"]){
    const t=own.get(name).type;ck("unchanged_actual_caps_base_width:"+name,t.includes("capsB width rows = true")&&t.includes("b = 0 ∨ b = 80 ∨ b = 160")&&t.includes("6 ≤ width")&&!/\bh27\b|\bh36\b|\bcode\b/.test(t));
  }
  ck("no_concrete_certificate_instance",!Object.values(bundle.subjects).some(s=>/^def \w+ : Certificate6/m.test(s.text)));
  return {schema:"p196-remaining7-depth6-independent-comparison-v1",status:"PASS_SOURCE_MATH_API_NATIVE_PENDING",counts:{checks:checks.length,failures:0,own:20,called:40,prints:11,whole_sources:bundle.sources.length,later_actual_transports:16,early_actual_transports:4,import_closure_modules:order.length},checks,dependency_order:order,
    scope:"Whole source, exact API spans, retained supplier interfaces, same-row carry and extension proof, four-inlet window and all16 later actual steps. No recurrence/finite predicate, query, original cache or native evaluation.",
    numerical_claim:false,finite_certificate_instantiated:false,original_sources_changed:false};
}
