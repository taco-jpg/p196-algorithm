return function(input){
 const original=input.donor;let source=original;const edits=[];
 function one(before,after){if(source.split(before).length!==2)throw Error("Unique source span required: "+before.slice(0,90));source=source.replace(before,after);edits.push({before,after});}
 function all(before,after){const count=source.split(before).length-1;if(!count)throw Error("Missing token "+before);source=source.split(before).join(after);edits.push({before,after,count});}
 all("FirstJSixColumnImmediateNCuts","FirstJSixColumnImmediateOCuts");
 all("FirstJSixColumnActualNSupplier","FirstJSixColumnActualOSupplier");
 one("Actual nongrowing predecessor of a retained M prefix.","Actual predecessor of a retained N prefix, with both width phases preserved.");
 all("survivingMNPairs","survivingNOPairs");
 one("p.headD 0 = 16 ∧ q.headD 0 = 8","p.headD 0 = 8 ∧ (q.headD 0 = 4 ∨ q.headD 0 = 17)");
 one("pq.1.headD 0 = 16 ∧ pq.2.headD 0 = 8","pq.1.headD 0 = 8 ∧ (pq.2.headD 0 = 4 ∨ pq.2.headD 0 = 17)");
 all("numeric196_M_has_nongrowing_N","numeric196_N_has_mixed_O");
 one("(ht : 57 ≤ t)","(ht : 56 ≤ t)");
 all("sevenMTargets","sevenNTargets");
 all("numeric196_M_predecessor_supported","numeric196_N_predecessor_supported");
 one("columnSum e N 0 = 8 ∧ carry (columnSum e N) N = 0 ∧ N = L := by",
 "((columnSum e N 0 = 4 ∧ carry (columnSum e N) N = 0 ∧ N = L) ∨\n       (columnSum e N 0 = 17 ∧ carry (columnSum e N) N = 1 ∧ N + 1 = L)) := by");
 const begin=source.indexOf("  have hMOuter := hOuters.1"),end=source.indexOf("\n#print axioms",begin);if(begin<0||end<0)throw Error("phase span");
 const old=source.slice(begin,end);
 const phase=`  have hCurrentOuter := hOuters.1
  change columnSum d L 0 = 8 at hCurrentOuter
  have hPhase :
      (columnSum e N 0 = 4 ∧ carry (columnSum e N) N = 0 ∧ N = L) ∨
      (columnSum e N 0 = 17 ∧ carry (columnSum e N) N = 1 ∧ N + 1 = L) := by
    rcases hOuters.2 with hSmall | hLarge
    · change columnSum e N 0 = 4 at hSmall
      have hZero : carry (columnSum e N) N = 0 := by
        rcases actual_overflow_cases e N he.2.1 with hc | hc
        · exact hc
        · have hOverflow := next_column_overflow_outer (columnSum e N) N he.1 hc
          have hCol0 := hCols 0 (by omega)
          rw [hCol0, hCurrentOuter, hSmall] at hOverflow
          omega
      have hExactWidth : N = L := by
        simpa [nextWidth, hZero] using hWidth
      exact Or.inl ⟨hSmall, hZero, hExactWidth⟩
    · change columnSum e N 0 = 17 at hLarge
      have hGrow : carry (columnSum e N) N = 1 :=
        OverflowNormalizationNine.outer_large_overflow
          (columnSum e N) N hAdm (by omega)
      have hExactWidth : N + 1 = L := by
        simpa [nextWidth, hGrow] using hWidth
      exact Or.inr ⟨hLarge, hGrow, hExactWidth⟩
  exact ⟨e, N, he, hN, hWidth, hCols, hPred, hPair, hPhase⟩
`;
 one(old,phase);
 const name="numeric196_N_has_mixed_O",start=source.indexOf("theorem "+name),finish=source.indexOf(" := by",start);
 if(start<0||finish<0)throw Error("public signature");
 const signature=source.slice(start,finish).replace("theorem "+name,"example");
 const audit="import P196.Direct196Nongrowth.FirstJSixColumnActualOSupplier\n\nopen Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization\nopen SevenColumnProjection SevenColumn.Certificate\nopen Direct196Nongrowth.FirstJSixColumnImmediateOCuts\nopen Direct196Nongrowth.FirstJSixColumnActualOSupplier\nset_option autoImplicit false\n\n"+signature+" :=\n  numeric196_N_has_mixed_O t ht d L hd hL hTarget\n\n#print axioms Direct196Nongrowth.FirstJSixColumnActualOSupplier.numeric196_N_has_mixed_O\n";
 return {source,audit,edits,publicName:name};
};