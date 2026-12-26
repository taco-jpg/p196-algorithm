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
