function checkIncomingProjection(data,H) {
 const {old,current,parts,provenance}=data,checks=[];
 const C=(id,b)=>checks.push({id,passed:!!b});
 const eq=(a,b)=>H.canon(a)===H.canon(b);
 const p=(id,t,w)=>{const h=H.pins(t);C(id+".bytes",h.bytes===w.bytes);C(id+".sha256",h.sha256===w.sha256);};
 p("actual_admitted_source",old,provenance.source_binding);
 p("actual_current_source",current,provenance.complete_intermediate);
 const a=old.indexOf("private theorem first_eight_coordinates"),b=old.indexOf("private theorem incoming_fifteenth_from_three"),c=old.indexOf("private theorem physical_fifteenth_zero_cut");
 const d=old.indexOf("private theorem actual_fifteenth_lower"),e=old.indexOf("theorem actual196_0001000_ten_eight_seventeen_fourteen_fifth_column_support");
 C("all_original_span_boundaries",a>=0&&a<b&&b<c&&c<d&&d<e);
 const helpers=old.slice(a,b),oldIncoming=old.slice(b,c),oldActual=old.slice(d,e);
 p("exact_helper_prefix",helpers,provenance.exact_private_helper_prefix);
 p("old_incoming",oldIncoming,provenance.incoming_adaptation.old);
 p("new_incoming",parts.incoming,provenance.incoming_adaptation.new);
 p("old_actual",oldActual,provenance.actual_adaptation.old);
 p("new_actual",parts.actual,provenance.actual_adaptation.new);
 C("all17_helpers_preserved",current.includes(helpers)&&helpers.match(/^private theorem /gm).length===17);
 const incomingGroups=[
 ["private theorem incoming_fifteenth_from_three","private theorem incoming_three_seed"],
 ["    9 ≤ U 15 := by\n","    P 13 = 13 ∧ P 14 = 9 ∧ carry P 15 = 1 ∧\n      carry P (W - 15) = 0 ∧ 9 ≤ U 15 := by\n"],
 ["  omega\n\n","  exact ⟨hP13exact, hP14, hPLow15, hPHigh15, by omega⟩\n\n"]
 ];
 function transform(label,original,currentText,groups) {
  let x=original;
  for(let i=0;i<groups.length;i++){
   const [before,after]=groups[i];
   C(label+".unique_forward."+i,x.split(before).length-1===1);
   x=x.replace(before,after);
  }
  C(label+".whole_forward",x===currentText);
  let y=currentText;
  for(let i=groups.length-1;i>=0;i--){
   const [before,after]=groups[i];
   if(after===""){
    const anchor="      have hW16 : 16 ≤ W := by omega\n";
    C(label+".unique_inverse_anchor."+i,y.split(anchor).length-1===1);
    y=y.replace(anchor,anchor+before);
   }else{
    C(label+".unique_inverse."+i,y.split(after).length-1===1);
    y=y.replace(after,before);
   }
  }
  C(label+".whole_inverse",y===original);
 }
 transform("incoming",oldIncoming,parts.incoming,incomingGroups);
 const actualGroups=[
 ["private theorem actual_fifteenth_lower","private theorem actual_incoming_three_seed"],
 ["    columnSum d L 14 = 3 → 17 ≤ L ∧ 9 ≤ columnSum d L 15 := by\n","    columnSum d L 14 = 3 →\n    ∃ (p : Nat → Nat) (W : Nat),\n      Canonical (orbit 196 (t - 1)) p W ∧ 16 ≤ W ∧ L = W + 1 ∧\n      carry (columnSum p W) W = 1 ∧\n      (∀ i, i < W + 1 → nextColumns (columnSum p W) W i = columnSum d L i) ∧\n      columnSum p W 0 = 10 ∧\n      columnSum p W 13 = 13 ∧ columnSum p W 14 = 9 ∧\n      carry (columnSum p W) 15 = 1 ∧ carry (columnSum p W) (W - 15) = 0 ∧\n      9 ≤ columnSum d L 15 := by\n"],
 ["      have hL17 : 17 ≤ L := by omega\n",""],
 ["      have hLower15 : 9 ≤ columnSum d L 15 :=\n        incoming_fifteenth_from_three\n","      have hSeed :=\n        incoming_three_seed\n"],
 ["      exact ⟨hL17, hLower15⟩\n","      exact ⟨p, W, hp, hW16, hLW, hGrowP, hPU, hP0, hSeed⟩\n"]
 ];
 transform("actual",oldActual,parts.actual,actualGroups);
 C("whole_assembled_proof_parts",current.includes(helpers+parts.incoming+parts.actual));
 C("same_original_17_14_telescope",oldActual.slice(oldActual.indexOf("\n    (t : Nat)"),oldActual.indexOf("    columnSum d L 4 = 9 →"))===parts.actual.slice(parts.actual.indexOf("\n    (t : Nat)"),parts.actual.indexOf("    columnSum d L 4 = 9 →")));
 C("same_original_five_implications",parts.actual.includes("    columnSum d L 4 = 9 → columnSum d L 5 = 8 →\n    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 17 →"));
 C("same_continuation_witness_destructure",parts.actual.includes("a, p, V, W, ha, hp, hVeight, hWV, hLW, hGrowA, hGrowP,\n        hAP, hPU, hGrand, hPred, _hPcut⟩ := hEight"));
 C("canonical_admissible_same_predecessor",parts.actual.includes("NormalizationBridge.canonical_admissible (orbit 196 (t - 1)) p W hp"));
 C("same_witness_incoming_call",parts.actual.includes("(columnSum a V) (columnSum p W) (columnSum d L) V W\n          hAad hPad hV14 hW16 hGrowA hGrowP hAP hPU"));
 C("same_existing_seed_facts_returned",parts.incoming.endsWith("  exact ⟨hP13exact, hP14, hPLow15, hPHigh15, by omega⟩\n\n"));
 C("no_free_witness_resampling",!parts.actual.includes("Classical.choose")&&!parts.actual.includes("by_cases")&&!parts.actual.includes("rcases (show"));
 C("private_intermediate_only",(current.match(/^private theorem /gm)||[]).length===19&&(current.match(/^theorem /gm)||[]).length===0);
 C("no_admitted_proof_placeholders",!/^\s*(?:axiom|constant)\s|(?<![A-Za-z])(?:sorry|admit)(?![A-Za-z])/m.test(current));
 C("options_preserved",eq(old.match(/^set_option.*$/gm),current.match(/^set_option.*$/gm)));
 C("only_actual_Fifth_import",(current.match(/^import.*$/gm)||[]).join("\n")==="import P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFifthColumnSupport");
 C("generic_supplier_not_claimed",provenance.generic_finite_tail_proof_present===false&&provenance.target_public_exclusion_present===false&&provenance.native_acceptance===false);
 C("static_only_no_native",provenance.native_execution===0);
 return {schema:1,status:checks.every(x=>x.passed)?"PASS_BOUNDED_EXTRACTION_DATA":"FAIL",check_count:checks.length,failed:checks.filter(x=>!x.passed).length,checks};
}

function checkPublicComposition(files,extraction,H){
 const checks=[],C=(id,b)=>checks.push({id,passed:!!b});
 const s=files["OuterElevenTenEightSeventeenFourteenThreeZeroCut.lean.txt"],a=files["FullTypeAudit.lean.txt"],t=JSON.parse(files["PUBLIC_TYPES.json"]),old=files["RetainedFifthSource.lean.txt"],oa=files["RetainedFifthAudit.lean.txt"];
 const oldName="actual196_0001000_ten_eight_seventeen_fourteen_fifth_column_support",name="actual196_0001000_ten_eight_seventeen_fourteen_three_zero_cut";
 const type=(s,n)=>{const i=s.indexOf("theorem "+n);return s.slice(i+("theorem "+n).length,s.indexOf(" := by",i));};
 const example=s=>{const i=s.indexOf("\nexample");return s.slice(i+8,s.indexOf(" :=",i));};
 const marker="    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 17 →\n";
 const split=s=>[s.slice(0,s.indexOf(marker)+marker.length),s.slice(s.indexOf(marker)+marker.length)];
 const [p,c]=split(type(old,oldName)),[lp,lc]=split(example(oa));
 C("source_pin",H.pins(s).sha256==="52780be4faa6559f03a07d714a83daf8f73b8de88bdb69d360232d21a7ce4782");
 C("source_type",type(s,name)===t.source_type);
 C("original17_14_five",split(t.source_type)[0]===p&&p===lp);
 C("retained_entire_source_conclusion",t.retained_source_conclusion===c);
 C("retained_entire_literal_conclusion",t.retained_literal_conclusion===lc);
 C("source_old_plus_new",t.source_type===p+"    (\n"+c+"\n    ) ∧\n"+t.added_conclusion);
 C("literal_old_plus_new",t.literal_audit_type===lp+"    (\n"+lc+"\n    ) ∧\n"+t.added_conclusion);
 C("audit_type",example(a)===t.literal_audit_type);
 C("literal_no_assignment",!t.literal_audit_type.includes(":="));
 C("literal_no_command",!t.literal_audit_type.includes("#print"));
 C("one_audit_assignment",(a.match(/:=/g)||[]).length===1);
 C("one_current_axiom_report",(a.match(/^#print axioms /gm)||[]).length===1);
 C("initial_LF",t.source_type.startsWith("\n")&&t.literal_audit_type.startsWith("\n"));
 C("metadata_counts",t.original_binders===17&&t.original_premises===14&&t.original_conclusion_implications===5&&t.new_public_premises===0);
 const begin=s.indexOf("private theorem first_eight_coordinates"),end=s.indexOf("\ntheorem "+name),xb=extraction.indexOf("private theorem first_eight_coordinates"),xe=extraction.indexOf("#print axioms actual_incoming_three_seed");
 C("exact_private_extraction",s.slice(begin,end).trimEnd()===extraction.slice(xb,xe).trimEnd());
 const proof=files["PublicProof.lean.part"];
 C("public_proof_attached",s.includes(" := by\n"+proof));

 const fragments={
  old_result:"refine ⟨hOld, ?_⟩",
  same_two:"have hTwo := hOld.1.1.1.1.2 hUten",
  same_third:"have hThird := hOld.1.1.1.2 hUten",
  same_fourth:"have hFourth := hOld.1.1.2 hUten",
  same_seed:"obtain ⟨p, W, hp, hW16, hLW, hGrowP, hPU, hP0,\n      _hP13, hP14, hPLow15, hPHigh15, _hU15⟩",
  same_predecessor:"NormalizationBridge.canonical_admissible (orbit 196 (t - 1)) p W hp",
  same_current:"NormalizationBridge.canonical_admissible (orbit 196 t) d L hcan",
  generic_rows_width_index:"(columnSum p W) (columnSum d L) W L 15 hPad hUad hGrowP hLW.symm",
  same_transition:"intro i hi\n        exact hPU i (by omega)",
  head_ten:"(by simpa only [hP0] using (by decide : (10 : Nat) ≠ 9))",
  actual_tail_facts:"hP14 hPLow15 hPHigh15",
  regular_branch:"rcases hRegular.1 with hFour | hNine <;> omega",
  fourth_formula:"rw [hCut] at hQ14\n      omega",
  old_support:"have hSupport := ((hOld.2 hUten).2.2 hU14).1",
  final_conjunction:"exact ⟨hCut, hNot14, by omega⟩"
 };
 for(const [k,v]of Object.entries(fragments))C("composition."+k,proof.includes(v));
 C("generic_source_exact",H.pins(files["GenericMirrorTail.lean.txt"]).git_blob_sha1==="65c2c085d655f63545e42b883d2e317446b351ed");
 C("generic_audit_exact",H.pins(files["GenericMirrorTailAudit.lean.txt"]).git_blob_sha1==="c9da75aa8798f39737708c65852a9930d4707720");
 C("generic_Foundation_only",(files["GenericMirrorTail.lean.txt"].match(/^import .*$/gm)||[]).join("\n")==="import P196.Foundations.LychrelDigitSums");
 C("retained_Fifth_source",H.pins(old).sha256==="80181fa617107aec798e75da3085a183b3a7bdb1b03073e7e2c1fda22fafc7b7");
 C("retained_Fifth_audit",H.pins(oa).sha256==="766c6317529d295aed36bf0f8972da80b79152f817675e93e26a843cda488c90");
 return {schema:1,status:checks.every(x=>x.passed)?"PASS_BOUNDED_PUBLIC_COMPOSITION_DATA":"FAIL",check_count:checks.length,failed:checks.filter(x=>!x.passed).length,checks};
}

function verifyPair54(input,H) {
  const checks=[],C=(id,b,detail)=>{const row={id,passed:!!b};if(detail!==undefined)row.detail=detail;checks.push(row);};
  const eq=(a,b)=>H.canon(a)===H.canon(b);
  const pin=(id,text,want)=>{const p=H.pins(text);for(const k of ["bytes","sha256","git_blob_sha1"])if(want[k]!==undefined)C(id+"."+k,p[k]===want[k]);};
  const f=input.source,c=input.context,cl=JSON.parse(c["CURRENT_SOURCE_CLOSURE.json"]);
  const mf=JSON.parse(c["ORIGINAL_ACCEPTED51_MANIFEST.json"]),oldcl=JSON.parse(c["ORIGINAL_ACCEPTED54_CLOSURE.json"]);
  const ad=JSON.parse(c["ACCEPTED_THREE_ORIGINAL_RECEIPT.json"]),bind=JSON.parse(c["CONTEXT_BINDINGS.json"]);
  C("exact_current_source_inventory",eq(Object.keys(f).sort(),input.source_rows.map(r=>r.path).sort()));
  C("exact_current_context_inventory",eq(Object.keys(c).sort(),input.context_rows.map(r=>r.path).sort()));
  for(const [kind,files,rows,dir] of [["source",f,input.source_rows,input.source_directory],["context",c,input.context_rows,input.context_directory]]) {
    const D=Object.fromEntries(dir.map(r=>[r.name,r])),actualTree=input.actual_trees[kind],AT=Object.fromEntries(actualTree.tree.map(r=>[r.path,r]));
    for(const row of rows) {
      pin("whole."+kind+"."+row.path,files[row.path],row);
      C("git."+kind+"."+row.path,D[row.path]?.type==="file"&&D[row.path].sha===row.git_blob_sha1&&D[row.path].size===row.bytes&&row.mode==="100644"&&AT[row.path]?.mode===row.mode&&AT[row.path].type==="blob"&&AT[row.path].sha===row.git_blob_sha1&&AT[row.path].size===row.bytes);
    }
    C("tree."+kind,H.treeFromFiles(rows).sha===input.expected_packet_trees[kind]&&actualTree.sha===input.expected_packet_trees[kind]&&actualTree.tree.length===rows.length);
  }
  C("context_raw_parent",input.context_raw.sha==="71e55aad60f3b8c26dd03ad7d1184a0469f1d754"&&input.context_raw.tree.sha==="18a4ed80ed92355efee8fe5fe332c9e902c215c9"&&eq(input.context_raw.parents.map(x=>x.sha),["82c2649cc94a021cc34a76c3a9a6e56c414fdda9"]));
  C("selected_corrected_source",cl.source_candidate===bind.source_candidate&&cl.source_candidate==="82c2649cc94a021cc34a76c3a9a6e56c414fdda9");
  C("scope_exact54_2_2_6",cl.accepted_inputs===54&&cl.new_modules===2&&cl.endpoints===2&&cl.native_stages===6&&cl.explicit_arguments===33&&cl.pending_admission_inputs===0);
  C("new_native_absent",cl.native_execution===false&&cl.native_acceptance===false&&bind.native_executions===0&&bind.original_provider_acquisitions===0);
  for(const r of bind.inherited_context)pin("context_authority."+r.file,c[r.file],r);
  C("admission_exact54",ad.status==="GENUINE_ROOT_ORIGINAL_NATIVE_ADMISSION"&&ad.accepted_modules===3&&ad.accepted_endpoints===3&&ad.accepted_inputs_before===51&&ad.branch_closure_count_after===54);
  C("admission_run_identity",ad.original_run.run===52013113350&&ad.original_run.job===160819869876&&ad.original_run.attempt===1&&ad.original_run.head==="cfda06fa3779c6067bacbcefa00816abbfbdb824"&&ad.original_run.status==="success"&&ad.original_run.native_processes_started===9);
  C("admission_historical_log_qualification",ad.original_run.log_attempts===1&&ad.original_run.log_outcome==="Transport closed, no complete raw log string; no retry."&&ad.original_run.artifact_attempts===1);
  C("old_context_kept_historical",oldcl.accepted_inputs===51&&oldcl.new_modules===3&&oldcl.total_nodes===54&&oldcl.native_acceptance===null&&oldcl.new_object===null);
  C("accepted_51_exact_count",mf.imports.length===51&&cl.accepted_records.length===54);
  for(let i=0;i<51;i++) {
    const a=cl.accepted_records[i],b=mf.imports[i];
    C("old_record."+i,eq(a,{module:b.module,imports:b.imports,source:b.source,object:b.object,historical_record_index:i,authority:"ORIGINAL_ACCEPTED51_MANIFEST.json"}));
    C("old_graph."+i,eq(oldcl.graph[b.module],b.imports));
    C("old_provider_bound."+i,!!a.source.sha256&&!!a.object.sha256&&a.source.bytes>0&&a.object.bytes>0);
  }
  for(let i=0;i<3;i++) {
    const a=cl.accepted_records[51+i],b=ad.targets[i];
    const wanted={module:b.module,imports:b.source_imports,source:b.source,audit:b.audit,object:b.object,authority_commit:"f2127f41d18ac88a128ac2e1d67f8c4a5ad375d3",authority_file:"ACCEPTED_THREE_ORIGINAL_RECEIPT.json",full_original_endpoint:b.endpoints[0],trace_sha256:b.trace_sha256,canonical_replay_key:b.canonical_replay_key};
    C("new_admitted_record."+i,eq(a,wanted));
    C("new_admitted_graph."+i,eq(oldcl.graph[b.module],b.source_imports));
    C("new_admitted_nulls."+i,a.trace_sha256===null&&a.canonical_replay_key===null);
    C("new_admitted_mode."+i,a.source.original_permission_mode===420&&a.object.original_permission_mode===420);
  }
  const G=Object.fromEntries(cl.graph),T=Object.fromEntries(cl.target_graph),nodes=Object.keys(G),order=cl.topological_order;
  C("graph_unique56",cl.graph.length===56&&nodes.length===56&&cl.total_nodes===56&&new Set(order).size===56&&order.length===56);
  C("accepted_graph_exact",eq(cl.accepted_graph,oldcl.graph)&&Object.keys(cl.accepted_graph).length===54);
  C("target_graph_two",Object.keys(T).length===2);
  const targetSet=new Set(cl.targets.map(t=>t.module)),acceptedSet=new Set(cl.accepted_records.map(r=>r.module));
  C("accepted_and_new_disjoint",acceptedSet.size===54&&targetSet.size===2&&[...targetSet].every(m=>!acceptedSet.has(m)));
  let pe=0,se=0;
  for(const [m,deps]of Object.entries(G)) {
    C("graph_imports."+m,eq(deps,T[m]||cl.accepted_graph[m]));
    C("order_contains."+m,order.includes(m));
    for(let j=0;j<deps.length;j++) {
      const d=deps[j];if(G[d]){pe++;C("edge."+m+"."+j,order.indexOf(d)<order.indexOf(m));}
      else {se++;C("standard."+m+"."+j,/^(Std|Lean|Init)(\.|$)/.test(d));}
    }
  }
  C("edge_totals",pe===93&&se===5&&cl.project_edges===pe&&cl.standard_edges===se);
  C("known_foreign_failed_dependency_absent",nodes.every(n=>!n.includes("Source35OriginalRowIdentification")));
  const moduleGeneric="P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineMirrorTailForcesHighCut";
  C("generic_direct_Foundation",eq(G[moduleGeneric],["P196.Foundations.LychrelDigitSums"]));
  const reachable=new Set();function visit(n){if(reachable.has(n))return;reachable.add(n);for(const d of G[n]||[])if(G[d])visit(d);}visit(moduleGeneric);
  C("generic_project_cone_exact",eq([...reachable].sort(),[moduleGeneric,"P196.Foundations.LychrelDigitSums"].sort()));
  const imports=s=>[...s.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]);
  const theoremType=(s,n)=>{const at=s.indexOf("theorem "+n);return s.slice(at+("theorem "+n).length,s.indexOf(" := by",at));};
  const exampleType=s=>{const at=s.indexOf("\nexample");return s.slice(at+8,s.indexOf(" :=",at));};
  function binders(type) {
    let i=0,out=[];while(i<type.length) {
      while(/\s/.test(type[i]||"")&&i<type.length)i++;
      if(type[i]!=="(")break;let depth=0,start=i;
      do{if(type[i]==="(")depth++;if(type[i]===")")depth--;i++;}while(depth&&i<type.length);
      const body=type.slice(start+1,i-1),colon=body.indexOf(":");out.push(...body.slice(0,colon).trim().split(/\s+/));
    }return out;
  }
  for(let i=0;i<2;i++) {
    const t=cl.targets[i],s=f[t.source_file],a=f[t.audit_file],name=t.endpoint.split(".").pop();
    pin("target_source."+t.label,s,t.source);pin("target_audit."+t.label,a,t.audit);
    C("imports."+t.label,eq(imports(s),t.source_imports)&&eq(imports(a),t.audit_imports)&&eq(imports(s),G[t.module])&&eq(imports(a),[t.module]));
    C("namespace."+t.label,s.includes("\nnamespace "+t.module+"\n")&&s.trimEnd().endsWith("end "+t.module));
    C("complete_type."+t.label,theoremType(s,name)===t.complete_source_type&&exampleType(a)===t.complete_literal_audit_type);
    C("initial_LF."+t.label,t.complete_source_type.startsWith("\n")&&t.complete_literal_audit_type.startsWith("\n"));
    C("argument_count."+t.label,binders(t.complete_source_type).length===(i===0?16:17)&&t.explicit_arguments===(i===0?16:17));
    C("premises_implications."+t.label,t.proof_premises===(i===0?11:14)&&t.conclusion_implications===(i===0?0:5));
    C("audit_one_assignment."+t.label,(a.match(/:=/g)||[]).length===1&&(a.match(/^#print axioms /gm)||[]).length===1);
    C("audit_complete_endpoint."+t.label,a.includes("#print axioms "+(i===0?name:t.endpoint)));
    C("source_options."+t.label,s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false"));
    const code=s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
    C("no_escape_hatches."+t.label,!/\b(sorry|admit|axiom|unsafe|native_decide)\b|set_option\s+(?:debug\.|trace\.|compiler\.|linter\.unusedVariables\s+false)/.test(code));
  }
  const gt=cl.targets[0],gs=f[gt.source_file];
  C("generic_source_unchanged_blob",H.pins(gs).git_blob_sha1==="65c2c085d655f63545e42b883d2e317446b351ed");
  C("generic_audit_unchanged_blob",H.pins(f[gt.audit_file]).git_blob_sha1==="c9da75aa8798f39737708c65852a9930d4707720");
  C("generic_full_literal_equals_source",gt.complete_source_type===gt.complete_literal_audit_type);
  const genericFragments={
    bit_bound:"carry_bounded q Q hq.2.2.1 (Q-s) (Nat.sub_le Q s)",
    zero_case:"have hqZero : carry q (Q-s) = 0 := by omega",
    finite_step:"∀ i, s ≤ i → i < V →",
    same_previous:"v (i-1) = 9 →",
    same_low:"carry v i = 1 →",
    same_high:"carry v (V-i) = 0 →",
    same_output_high:"carry q (Q-i) = 0 →",
    delayed_nine:"folded_delay_update v V (i-1) hiPrevious hv.2.2.2.1",
    actual_growth:"folded_emission_overflow v V i hiV hvG",
    actual_join:"simpa only [hLow, hDelay] using hj.symm.trans h",
    output_upper:"(folded_carry_transition q Q i hiQ hq.2.2.2.1).2",
    next_output_bound:"(Q-(i+1)) (Nat.sub_le Q (i+1))",
    input_bound:"have hvBound := hv.2.2.1 i hiV",
    next_low:"(folded_carry_transition v V i hiV hv.2.2.2.1).1",
    next_high:"(folded_carry_transition v V i hiV hv.2.2.2.1).2",
    actual_induction:"induction j with",
    initial_state:"exact ⟨hPrevious, hLow, hHigh, hqZero⟩",
    successor:"have hNext := hstep (s+j) (by omega) (by omega)",
    exact_index:"rw [hIndex, Nat.add_sub_cancel]",
    terminal:"have hFinal := hprop (V-s) (by omega)",
    endpoint_index:"have hEndIndex : s+(V-s) = V := by omega",
    symmetry:"using hv.2.2.2.1 0 hVPositive",
    contradiction:"exact hHead (hSymmetric.trans hLast)"
  };
  for(const [name,text]of Object.entries(genericFragments))C("generic_proof."+name,gs.includes(text));
  const oldIndex=JSON.parse(f["GENERIC_INDEPENDENT_INDEX.json"]);
  C("old_combined_review_not_relabelled",oldIndex.status==="PASS_SOURCE_REVIEW_WITH_KNOWN_FAILED_IMPORTED_DEPENDENCY"&&oldIndex.native_ready===false&&oldIndex.known_inherited_native_failure.selected_source_unchanged===true);
  C("current_generic_selection_same",oldIndex.selected_generic===gt.source.git_blob_sha1&&oldIndex.selected_generic_audit===gt.audit.git_blob_sha1);
  C("historical_qualification_explicit",cl.targets[0].genuine_independent_review_index==="27edb8612aa9e6896ab2b0ec86d7556f6573decf"&&cl.targets[1].genuine_independent_review_index===null);
  const foundation=cl.accepted_records.find(r=>r.module==="P196.Foundations.LychrelDigitSums");
  pin("Foundation_accepted_body",input.foundation,foundation.source);
  C("Foundation_full_Git",H.pins(input.foundation).git_blob_sha1==="8a865176625283648a8a20dd2411ed77670eb0a2");
  for(const api of input.api_headers) {
    C("API.exact_header."+api.name,input.foundation.includes(api.header));
    pin("API.header_pin."+api.name,api.header,api);
    C("API.byte_offset."+api.name,H.pins(input.foundation.slice(0,input.foundation.indexOf(api.header))).bytes===api.utf8_offset);
  }
  C("Foundation_Admissible_structure",input.foundation.includes("0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧\n  (∀ i, i < L → q i = q (L - 1 - i)) ∧"));
  const correction=JSON.parse(f["AUDIT_DELIMITER_CORRECTION.json"]);
  C("audit_defect_static_only",correction.status==="STATIC_ONLY_AUDIT_DELIMITER_CORRECTION"&&correction.observed_native_failure===false&&correction.source_bytes_unchanged===true);
  for(const [name,d]of Object.entries(correction.inverse)) {
    const old=input.prior_changed[name],now=f[name],at=d.offset_characters;
    pin("audit_correction.old."+name,old,d.old);pin("audit_correction.new."+name,now,d.new);
    C("audit_correction.forward."+name,old.slice(at,at+d.old_span.length)===d.old_span&&old.slice(0,at)+d.new_span+old.slice(at+d.old_span.length)===now);
    C("audit_correction.inverse."+name,now.slice(at,at+d.new_span.length)===d.new_span&&now.slice(0,at)+d.old_span+now.slice(at+d.new_span.length)===old);
  }
  C("native_delegation_only_metadata",JSON.parse(f["SOURCE_SCOPE.json"]).generic_supplier.native_owner===64&&JSON.parse(f["SOURCE_SCOPE.json"]).generic_supplier.native_ownership_delegation_event===9935&&JSON.parse(f["SOURCE_SCOPE.json"]).generic_supplier.native_admitted===false);
  const extraction={old:f["RetainedFifthSource.lean.txt"],current:input.extraction.current,parts:{incoming:input.extraction.incoming,actual:input.extraction.actual},provenance:JSON.parse(input.extraction.provenance)};
  const er=checkIncomingProjection(extraction,H),pr=checkPublicComposition(f,input.extraction.current,H);
  for(const r of er.checks)C("same_P_extraction."+r.id,r.passed);
  for(const r of pr.checks)C("public_composition."+r.id,r.passed);
  C("extraction_exact50",er.check_count===50&&er.failed===0);
  C("composition_exact36",pr.check_count===36&&pr.failed===0);
  C("fifth_source_matches_actual_admission",H.pins(f["RetainedFifthSource.lean.txt"]).sha256===ad.targets[2].source.sha256);
  C("fifth_audit_matches_actual_admission",H.pins(f["RetainedFifthAudit.lean.txt"]).sha256===ad.targets[2].audit.sha256);
  C("unique_check_ids",new Set(checks.map(x=>x.id)).size===checks.length);
  return {schema:1,status:checks.every(x=>x.passed)?"PASS_CURRENT54_TWO_SOURCE_DATA_REVIEW_UNCOMPILED":"FAIL",check_count:checks.length,failed:checks.filter(x=>!x.passed).length,subreports:{same_P:er,public_composition:pr},scope:{accepted_inputs:54,new_modules:2,full_endpoints:2,native_stages_not_executed:6,nodes:56,project_edges:93,standard_edges:5},checks};
}
