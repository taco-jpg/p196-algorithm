return function reviewLate333(P) {
  "use strict";
  const H = new Function(P.hash_helper.body)();
  const I = P.author_inputs.value, A = P.subject_packet.value;
  const checks = [];
  function need(id, condition, detail) { checks.push({id, passed:!!condition, detail:detail === undefined ? null : detail}); }
  const json = x => JSON.stringify(x,null,2)+"\n";
  const equal = (a,b) => JSON.stringify(a)===JSON.stringify(b);
  const norm = x => x.replace(/\s+/g," ").trim();
  const triple = p => ({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});
  function exact(id,body,pin) { const actual=H.pin(body); need(id,equal(actual,triple(pin)),{expected:triple(pin),actual}); }
  function mask(source) {
    let out="", block=0, line=false;
    for(let j=0;j<source.length;j++) {
      const a=source[j],b=source[j+1];
      if(line) { if(a==="\n"){line=false;out+="\n";}else out+=" "; continue; }
      if(block) {
        if(a==="/"&&b==="-"){block++;out+="  ";j++;continue;}
        if(a==="-"&&b==="/"){block--;out+="  ";j++;continue;}
        out+=a==="\n"?"\n":" ";continue;
      }
      if(a==="/"&&b==="-"){block=1;out+="  ";j++;continue;}
      if(a==="-"&&b==="-"){line=true;out+="  ";j++;continue;}
      out+=a;
    }
    if(block) throw Error("Unclosed Lean block comment");
    return out;
  }
  function imports(source) {
    return Array.from(mask(source).matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm),m=>m[1]);
  }
  function prints(source) { return Array.from(mask(source).matchAll(/^#print axioms ([A-Za-z0-9_.]+)\s*$/gm),m=>m[1]); }
  function definition(source,name) {
    const m=mask(source), re=new RegExp("^def "+name+"\\b","m"), start=m.search(re);
    if(start<0) throw Error("Missing definition "+name);
    const assignment=m.indexOf(" : Prop :=\n",start);
    if(assignment<0) throw Error("Missing Prop assignment "+name);
    const bodyStart=assignment+" : Prop :=\n".length;
    const tail=m.slice(bodyStart);
    const boundary=tail.search(/^(?:(?:private|protected|noncomputable)\s+)*(?:def|theorem|abbrev|instance|namespace|end|#print|set_option)\b/m);
    return source.slice(bodyStart,boundary<0?source.length:bodyStart+boundary).trimEnd();
  }
  function splitAnd(s) {
    const pairs={")":"(","]":"[","}":"{","⟩":"⟨"},opens=new Set(["(","[","{","⟨"]),stack=[],parts=[];
    let begin=0;
    for(let j=0;j<s.length;j++) {
      const c=s[j];
      if(opens.has(c)) stack.push(c);
      else if(pairs[c]) { if(stack.pop()!==pairs[c])throw Error("Mismatched delimiter"); }
      else if(c==="∧"&&stack.length===0) {parts.push(s.slice(begin,j).trim());begin=j+1;}
    }
    if(stack.length)throw Error("Unclosed delimiter");
    parts.push(s.slice(begin).trim());return parts;
  }
  exact("input.author_whole",json(I),P.author_inputs.pin);
  need("input.author_fixed_pin",P.author_inputs.pin.git_blob==="e45bfc37578c45d990354e10c8f04302f3b86537");
  exact("input.subject_whole",json(A),P.subject_packet.pin);
  need("input.subject_fixed_pin",P.subject_packet.pin.git_blob==="57f3249a8f7c3334ad27de73ab3c466cfacea7cc");
  exact("input.hash_helper",P.hash_helper.body,P.hash_helper.pin);
  need("input.hash_helper_fixed_pin",P.hash_helper.pin.git_blob==="7d7b238906d71611d127b26f82e32e94647fed9b");
  exact("input.actual_prefix_whole",P.additional_defining_api.body,P.additional_defining_api.pin);
  need("input.actual_prefix_fixed_pin",P.additional_defining_api.pin.git_blob==="bcdcd5c2d41de5dc14e9edb7ae10ab5f63494647");
  function targetReview(label,x,expected) {
    const p=x.plan,t=p.targets[0],c=x.contracts;
    exact(label+".source",x.source,expected.source);
    exact(label+".full_audit",x.full_audit,expected.full_audit);
    exact(label+".imported_audit",x.imported_audit,expected.imported_audit);
    exact(label+".contracts",json(c),expected.contracts);
    exact(label+".plan",json(p),expected.plan);
    need(label+".selected_target_module",t.module===expected.module && c.module===expected.module);
    for(const [field,key] of [["source","source"],["audit","full_audit"],["imported_audit","imported_audit"]])
      need(label+".target_pin."+field,equal(t[field],expected[key]));
    need(label+".source_imports",equal(imports(x.source),t.imports),imports(x.source));
    need(label+".public_theorem_count",(mask(x.source).match(/^theorem\s+/gm)||[]).length===expected.public_theorems);
    need(label+".predicate_count",(mask(x.source).match(/^def\s+/gm)||[]).length===expected.predicates);
    need(label+".contracts_counts",c.theorems.length===expected.public_theorems && c.definitions.length===expected.predicates &&
      c.counts.full_theorems===expected.public_theorems && c.counts.expanded_predicates===expected.predicates);
    need(label+".source_no_holes_or_extra_axioms",!/\b(?:sorry|admit|native_decide|axiom|unsafe)\b/.test(mask(x.source)));
    need(label+".target_uncompiled",t.status==="SOURCE_ONLY_UNCOMPILED" && t.object===null);
    const endpoints=c.theorems.map(z=>z.name).concat(c.definitions.map(z=>z.name));
    need(label+".target_theorem_endpoints",equal(t.theorem_endpoints,c.theorems.map(z=>z.name)));
    need(label+".target_definition_endpoints",equal(t.definition_endpoints,c.definitions.map(z=>z.name)));
    need(label+".source_axiom_queries",equal(prints(x.source),endpoints));
    need(label+".full_axiom_queries",equal(prints(x.full_audit),endpoints));
    need(label+".imported_axiom_queries",equal(prints(x.imported_audit),endpoints));
    need(label+".full_audit_import",equal(imports(x.full_audit),[t.module]));
    need(label+".imported_audit_import",equal(imports(x.imported_audit),[t.module]));
    need(label+".imported_audit_queries_only",mask(x.imported_audit).split("\n").every(z=>!z.trim()||z.startsWith("import ")||z.startsWith("#print axioms ")));
    for(const h of c.theorems) {
      const short=h.name.split(".").pop(), ex=h.literal_header.replace("theorem "+short,"example");
      need(label+".header."+short,x.source.includes(h.literal_header+" := by"));
      need(label+".audit_header."+short,x.full_audit.includes(ex+" := by"));
      need(label+".audit_application."+short,x.full_audit.includes("exact _root_."+h.name+" "+h.ordered_application+"\n"));
    }
    for(const d of c.definitions) {
      const short=d.name.split(".").pop(),body=definition(x.source,short);
      need(label+".definition_contract."+short,body===d.body);
      need(label+".literal_predicate_audit."+short,x.full_audit.includes("example"+d.binders+" :\n    "+short+" "+d.application+" =\n    ("+body.trim()+") := rfl"));
    }
  }
  targetReview("core",I.core,A.selected.core);
  targetReview("wrapper",I.wrapper,A.selected.wrapper);
  const api=Object.fromEntries(I.accepted_api_sources.map(x=>[x.module,x]));
  for(const x of I.accepted_api_sources) {
    exact("api.identity."+x.module,x.body,x.row.source);
    need("api.literal_row."+x.module,equal(x.row,I.core.plan.providers[x.module]));
    need("api.declared_imports."+x.module,equal(imports(x.body),x.row.imports));
  }
  const forwardPrefix=api["P196.Direct196Overflow.ForwardPrefix"].body;
  const forward=api["P196.Agent124ForwardInvariant.Agent124Forward"].body;
  const codeCert=api["P196.Agent117P2641.Agent124CodeCert"].body;
  need("core.forward_prefix_exact_type",norm(forwardPrefix).includes(norm("theorem late_prefix_mem (t L : Nat) (d : Nat → Nat) (hcan : Canonical (orbit 196 t) d L) (ht : 100 ≤ t) : 3 ≤ L ∧ Mem Agent124.FwdW3.fset (wordPrefix (columnSum d L) 3)")));
  need("core.Mem_exact_definition",norm(forward).includes(norm("def Mem (t : CodeTree) (w : List Nat) : Prop := (lookupC t (wordCode w)).isSome = true")));
  need("core.lookup_empty_definition",norm(codeCert).includes(norm("def lookupC : CodeTree → Nat → Option Nat | .empty, _ => none")));
  need("core.accepted_api_call",I.core.source.includes("_root_.Direct196Overflow.ForwardPrefix.late_prefix_mem t n d can late"));
  need("core.member_rewrite",I.core.source.includes("unfold Agent124.Forward.Mem at member\n  rw [head,excluded_three_three_three_prefix] at member\n  exact Bool.false_ne_true member"));
  need("core.no_Agent107_dependency",!I.core.source.includes("Agent107")&&!I.core.full_audit.includes("Agent107"));
  need("core.one_kernel_lookup_only",(mask(I.core.source).match(/decide\s+\+kernel/g)||[]).length===1 && !/decide\s+\+kernel/.test(mask(I.wrapper.source)));
  exact("core.moved_literal_pin",I.split.moved_literal,I.split.moved_literal_pin);
  need("core.moved_literal_retained",I.core.source.includes(I.split.moved_literal)&&I.unsplit.source.includes(I.split.moved_literal));
  need("core.old_lookup_observation_bound_only",I.lookup.word_code===8002&&equal(I.lookup.prefix,[3,3,3])&&I.lookup.result===null&&I.lookup.kernel_lookup_in_new_source==="decide +kernel; NOT_RUN");
  need("core.saved_lookup_source_binding",I.lookup.source_ids.tree===api["P196.Agent124ForwardInvariant.A124W3Tree"].row.source.git_blob&&I.lookup.source_ids.data0===api["P196.Agent124ForwardInvariant.A124W3Data000"].row.source.git_blob&&I.lookup.source_ids.data1===api["P196.Agent124ForwardInvariant.A124W3Data001"].row.source.git_blob&&I.lookup.source_ids.code_cert===api["P196.Agent117P2641.Agent124CodeCert"].row.source.git_blob);
  need("core.original_three_premises_only",I.core.contracts.theorems[0].ordered_application==="t n d can late head"&&I.core.contracts.theorems[0].literal_header.endsWith("(head : wordPrefix (columnSum d n) 3=[3,3,3]) : False"));

  const oldInner=definition(I.original.source,"TwelveSecondThirteenNineEarlierAt");
  const newInner=definition(I.wrapper.source,"TwelveSecondThirteenNineLateEarlierAt");
  const oldOuter=definition(I.original.source,"ThirteenFiveNineFifteenTwoPredecessorsAt");
  const newOuter=definition(I.wrapper.source,"ThirteenFiveNineFifteenLateTwoPredecessorsAt");
  const innerInverse=newInner.replace("  100≤t-2 ∧\n","").replace("    (\n    b<2 ∧","    b<2 ∧").replace("\n    ) ∧\n    (a=1 → R+1=K ∧ carry (columnSum z R) R=1)","");
  const outerInverse=newOuter.replace("  105≤t ∧\n","").replace("TwelveSecondThirteenNineLateEarlierAt (t-3) W a u w","TwelveSecondThirteenNineEarlierAt (t-3) W a u w");
  need("wrapper.inner_full_literal_inverse",innerInverse===oldInner,{old:H.pin(oldInner),recovered:H.pin(innerInverse)});
  need("wrapper.outer_full_literal_inverse",outerInverse===oldOuter,{old:H.pin(oldOuter),recovered:H.pin(outerInverse)});
  const fields=splitAnd(oldInner.slice(oldInner.indexOf("    b<2 ∧")));
  const oldOuterTuple=oldOuter.slice(oldOuter.indexOf("    (\n")+6,oldOuter.lastIndexOf("\n    ) ∧"));
  const outerFields=splitAnd(oldOuterTuple);
  need("wrapper.inner_all37_fields",fields.length===37,fields.length);
  need("wrapper.outer_all86_fields",outerFields.length===86,outerFields.length);
  need("wrapper.inner_canZ_field31",fields[30]==="Canonical (orbit 196 (t-2)) z R");
  need("wrapper.inner_mode_field37",fields[36].startsWith("((R=K ∧")&&fields[36].includes("(a=1 ∧ R+1=K ∧ carry (columnSum z R) R=1 ∧"));
  need("wrapper.inner_named_extraction",I.wrapper.source.includes("_cutY5,_terminalY,_sixthY,_reverseY,canZ,_adZ,_roomZ,_clockZ,\n    _nextZ,_mapsZ,modeZ⟩ := body"));
  need("wrapper.inner_original_witnesses",I.wrapper.source.includes("obtain ⟨can,head,aBit,uBit,width,clock,y,K,b,z,R,body⟩ := history\n  have retained := body"));
  need("wrapper.inner_same_reconstruction",I.wrapper.source.includes("exact ⟨late,can,head,aBit,uBit,width,clock,y,K,b,z,R,retained,selected⟩"));
  need("wrapper.inner_only_a1_selection",newInner.endsWith("(a=1 → R+1=K ∧ carry (columnSum z R) R=1)")&&I.wrapper.source.includes("intro aOne\n    rcases modeZ with nongrowing | growing"));
  need("wrapper.NG_original_first3",fields[36].includes("wordPrefix (columnSum z R) 5=[3,3*a,18-15*a,6+3*a*b-2*a,10+5*a-10*a*b]"));
  need("wrapper.NG_projection_head",I.wrapper.source.includes("have headZ := nongrowing.2.2.1"));
  need("wrapper.NG_a1_prefix_arithmetic",equal([3,3*1,18-15*1],[3,3,3]));
  for(const k of [0,1,2])need("wrapper.NG_getD_"+k,I.wrapper.source.includes("congrArg (fun xs : List Nat => xs.getD "+k+" 0) headZ"));
  need("wrapper.NG_prefix_reconstruction",I.wrapper.source.includes("change [columnSum z R 0,columnSum z R 1,columnSum z R 2]=[3,3,3]\n        rw [z0,z1,z2]"));
  need("wrapper.NG_same_time_exact_call",I.wrapper.source.includes("(_root_.Direct196Overflow.BThreeThreeThreeLateExclusion.actual_three_three_three_late_impossible\n          (t-2) R z canZ late firstThree)"));
  need("wrapper.G_width_and_carry_projections",I.wrapper.source.includes("exact ⟨growing.2.1,growing.2.2.1⟩"));
  need("wrapper.both_b_and_u_retained",newInner.includes("b<2 ∧")&&newInner.includes("u<2 ∧")&&newInner.includes("(a=0 → b=1)")&&!newInner.includes("b=0 ∧"));
  need("wrapper.outer_same_W_extraction",I.wrapper.source.includes("obtain ⟨can,head,uBit,width,clock,y,K,z,R,w,W,a,k,oldBody,oldEarlier⟩ := history"));
  need("wrapper.outer_same_W_call",I.wrapper.source.includes("have selected := refine_twelve_second_thirteen_nine_late\n    (t-3) W a u w oldEarlier (by omega)"));
  need("wrapper.outer_same_W_reconstruction",I.wrapper.source.includes("exact ⟨late,can,head,uBit,width,clock,y,K,z,R,w,W,a,k,oldBody,selected⟩"));
  need("wrapper.outer_explicit105",I.wrapper.contracts.theorems[1].literal_header.includes("(late : 105≤t)"));
  need("wrapper.inner_explicit_own100",I.wrapper.contracts.theorems[0].literal_header.includes("(late : 100≤t-2)"));
  need("wrapper.wordPrefix_definitional",norm(P.additional_defining_api.body).includes(norm("def wordPrefix (q : Nat → Nat) (k : Nat) : List Nat := segment q 0 k")));
  need("wrapper.segment_definitional",norm(P.additional_defining_api.body).includes(norm("def segment (q : Nat → Nat) (start : Nat) : Nat → List Nat | 0 => [] | n + 1 => q start :: segment q (start + 1) n")));
  exact("wrapper.original_source",I.original.source,I.original.plan.targets[0].source);
  need("wrapper.old_peer_source_binding",equal(I.original_source_peer.selected_source,I.original.plan.targets[0].source));
  need("wrapper.old_peer_report_binding",I.original_source_peer.paths["report.json"].git_blob==="aa5b8b71bb9729f864025005eefc4ba109e5f16f");
  let unsplit=I.wrapper.source
    .replace("import P196.Direct196Overflow.BThreeThreeThreeLateExclusion","import P196.Direct196Overflow.ForwardPrefix")
    .replace("The separate late333 core consumes the unchanged accepted forward","One lookup in the unchanged accepted forward")
    .replace("invariant and removes the two a=1","invariant removes the two a=1")
    .replace("/-- The entire old inner tuple is retained; only its late a=1 mode is selected. -/",I.split.moved_literal+"/-- The entire old inner tuple is retained; only its late a=1 mode is selected. -/")
    .replace("(_root_.Direct196Overflow.BThreeThreeThreeLateExclusion.actual_three_three_three_late_impossible\n          (t-2) R z canZ late firstThree)","(actual_three_three_three_late_impossible (t-2) R z canZ late firstThree)")
    .replace("end Direct196Overflow.BTwelveSecondThirteenNineLate\n","end Direct196Overflow.BTwelveSecondThirteenNineLate\n#print axioms Direct196Overflow.BTwelveSecondThirteenNineLate.actual_three_three_three_late_impossible\n");
  need("split.whole_unsplit_source_inverse",unsplit===I.unsplit.source,{expected:H.pin(I.unsplit.source),actual:H.pin(unsplit)});
  exact("split.original_source_pin",I.unsplit.source,I.split.original);
  exact("split.original_audit_pin",I.unsplit.full_audit,I.split.original_audit);
  exact("split.original_plan_pin",json(I.unsplit.plan),I.split.original_plan);
  need("split.no_native_failure_reclassification",I.split.status==="SOURCE_ONLY_RESTRUCTURING_NO_NATIVE_FAILURE"&&I.split.original_runtime_status==="UNCOMPILED; no native failure");
  const graphs={};
  function graphReview(label,p,expected) {
    const nodes={...p.providers,...p.pending_providers,...Object.fromEntries(p.targets.map(x=>[x.module,x]))};
    const names=Object.keys(nodes),pos=Object.fromEntries(p.topological_order.map((x,j)=>[x,j]));
    need(label+".graph_counts",names.length===expected.nodes&&Object.keys(p.graph).length===expected.nodes&&p.node_count===expected.nodes&&p.reachable_node_count===expected.nodes);
    need(label+".provider_counts",Object.keys(p.providers).length===expected.providers&&p.inherited_provider_count===expected.providers&&Object.keys(p.pending_providers).length===expected.pending&&p.pending_provider_count===expected.pending);
    need(label+".target_count",p.targets.length===1&&p.target_count===1);
    need(label+".topological_unique_complete",new Set(p.topological_order).size===names.length&&p.topological_order.length===names.length&&names.every(n=>Object.hasOwn(pos,n)));
    need(label+".standard_roots_literal",equal(p.standard_roots,["Lean","Std"]));
    let edges=0;const invalid=[];
    for(const n of names) {
      const row=nodes[n],im=p.graph[n];
      need(label+".graph_import_row."+n,equal(im,row.imports)&&row.module===n);
      for(const d of im||[]) {
        if(d.startsWith("P196.")){edges++;if(!nodes[d]||!(pos[d]<pos[n]))invalid.push([n,d]);}
        else if(!p.standard_roots.includes(d))invalid.push([n,d]);
      }
    }
    need(label+".edge_count_and_order",edges===expected.project_edges&&p.project_import_edges===edges&&invalid.length===0,{edges,invalid});
    const reachable=new Set();function visit(n){if(reachable.has(n))return;reachable.add(n);for(const d of p.graph[n]||[])if(d.startsWith("P196."))visit(d);}
    visit(p.targets[0].module);
    need(label+".minimal_reachable_closure",reachable.size===names.length&&names.every(n=>reachable.has(n)));
    need(label+".declared_minimal_order",equal(p.minimal_target_closures[p.targets[0].module],p.topological_order.filter(n=>reachable.has(n))));
    for(const [n,row] of Object.entries(p.providers))need(label+".whole_accepted_row_literal."+n,equal(row,I.original.plan.providers[n]));
    for(const [n,row] of Object.entries(p.pending_providers))need(label+".pending_source_only."+n,row.status==="SOURCE_ONLY_UNCOMPILED"&&row.object===null);
    need(label+".source_only_activity",p.status==="SOURCE_ONLY_UNCOMPILED"&&p.native_actions===0&&p.accepted_provider_replays===0&&p.object_acquisitions===0);
    graphs[label]={nodes:names.length,accepted:Object.keys(p.providers).length,pending:Object.keys(p.pending_providers).length,project_edges:edges};
  }
  graphReview("core",I.core.plan,A.selected.core);
  graphReview("wrapper",I.wrapper.plan,A.selected.wrapper);
  const wp=I.wrapper.plan.pending_providers;
  need("wrapper.pending135915_whole_original",equal(wp["P196.Direct196Overflow.BThirteenFiveNineFifteenReturn"],I.original.plan.pending_providers["P196.Direct196Overflow.BThirteenFiveNineFifteenReturn"]));
  need("wrapper.pendingW_whole_original_target",equal(wp["P196.Direct196Overflow.BTwelveSecondThirteenNineAncestry"],I.original.plan.targets[0]));
  need("wrapper.pending_core_whole_target",equal(wp[A.selected.core.module],I.core.plan.targets[0]));
  const originalRoutes=Object.fromEntries(I.original124_transport.rows.map(r=>[r.module,r]));
  need("transport.exact26_counts",I.transport.provider_count===26&&I.transport.rows.length===26&&new Set(I.transport.rows.map(r=>r.module)).size===26);
  let sourceBytes=0,objectBytes=0;
  for(const r of I.transport.rows) {
    const row=I.core.plan.providers[r.module];
    need("transport.whole_original_row."+r.module,equal(r,originalRoutes[r.module]));
    need("transport.selected_whole_provider."+r.module,equal(r.selected_record,row));
    need("transport.source_object_triples."+r.module,equal(r.raw_source,triple(row.source))&&equal(r.raw_object,triple(row.object)));
    need("transport.no_fresh_verification."+r.module,r.current_receiver_bytes_verified===false);
    sourceBytes+=r.raw_source.bytes;objectBytes+=r.raw_object.bytes;
  }
  need("transport.byte_totals",sourceBytes===461166&&objectBytes===26342944&&I.transport.raw_source_bytes===sourceBytes&&I.transport.raw_object_bytes===objectBytes);
  need("transport.existing_artifact_pin",I.transport.original_actions_artifact.id===17973092001&&I.transport.original_actions_artifact.run_id===52100455722&&I.transport.original_actions_artifact.bytes===472674181&&I.transport.original_actions_artifact.sha256==="37e63e87654d43afbbe8aca517ea96f6b974f16fd799321ea52e5460935013dc");
  need("transport.metadata_only",I.transport.status==="EXISTING_IMMUTABLE_TRANSPORT_METADATA_ONLY"&&I.transport.archive_acquisition===false&&I.transport.object_acquisition===false&&I.transport.source_status==="SOURCE_ONLY_UNCOMPILED");
  const failed=checks.filter(x=>!x.passed);
  return {schema:"p196-late333-independent-peer-actual-v1",status:failed.length?"FINDINGS":"PASS_SOURCE_IDENTITY_API_METADATA_ONLY",passed:checks.length-failed.length,failed:failed.length,findings:failed,graphs,source_files_reviewed:2,full_audits_reviewed:2,imported_audits_reviewed:2,core_public_theorems:1,wrapper_public_theorems:2,wrapper_predicate_bodies:2,retained_fields:{inner:fields.length,outer:outerFields.length},kernel:"NOT_RUN",Lean:"NOT_RUN",provider_replay:0,object_archive_acquisition:0,ref_actions:0,checks};
};
