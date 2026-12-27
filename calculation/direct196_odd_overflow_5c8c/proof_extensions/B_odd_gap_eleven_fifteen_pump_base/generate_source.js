function buildFifteenPumpBase(sample,checked){
 const N="Direct196Overflow.BOddGapElevenFifteenPumpBase",lit=x=>JSON.stringify(x),state=s=>"⟨"+s.map(x=>typeof x==="boolean"?(x?"true":"false"):String(x)).join(",")+"⟩";
 const definitions=[
  ["parameter","def parameter (_sample : Fin 1) : Nat := "+sample.m],
  ["currentWidth","def currentWidth (sample : Fin 1) : Nat := 2*parameter sample+11"],
  ["commonCut","def commonCut (sample : Fin 1) : Nat := parameter sample+2"],
  ["growth","def growth (_sample : Fin 1) : List Nat :=\n  "+lit(sample.growth)],
  ["forwardValues","def forwardValues (_sample : Fin 1) : List Nat :=\n  ["+sample.numbers.join(",")+"]"],
  ["seed","def seed (sample : Fin 1) : Nat := (forwardValues sample).getD 0 0"],
  ["digitRows","/-- Current-first rows from this same seed at times15,14,...,0. -/\ndef digitRows (_sample : Fin 1) : List (List Nat) :=\n  "+lit(sample.numbers.slice(0,16).reverse().map(n=>Array.from(n).reverse().map(Number)))],
  ["digit","def digit (sample : Fin 1) (r i : Nat) : Nat :=\n  ((digitRows sample).getD r []).getD i 0"],
  ["sourceWidth","def sourceWidth (_sample : Fin 1) (r : Nat) : Nat :=\n  ("+lit(sample.widths.slice().reverse())+").getD r 0"],
  ["midpoint","/-- The true oldest midpoint is defined from the original own width. -/\ndef midpoint (sample : Fin 1) : Nat := sourceWidth sample 15/2"],
  ["columns","def columns (sample : Fin 1) (r : Nat) : Nat → Nat :=\n  columnSum (digit sample r) (sourceWidth sample r)"],
  ["sampleWord","def sampleWord (sample : Fin 1) : List Nat :=\n  [11,11]++List.replicate (parameter sample) 0++\n    [11,11,11,0,11,11,11]++List.replicate (parameter sample) 0++[11,11]"],
  ["sourceStates","def sourceStates (sample : Fin 1) (n : Nat) : List State :=\n  (List.range 15).map fun r =>\n    actualState (sourceWidth sample (r+1)) (columns sample (r+1)) n"],
  ["expectedCommonCutStates","def expectedCommonCutStates (_sample : Fin 1) : List State :=\n  ["+checked.literals.commonCutStates.map(state).join(",")+"]"],
  ["expectedMidpointStates","def expectedMidpointStates (_sample : Fin 1) : List State :=\n  ["+checked.literals.midpointStates.map(state).join(",")+"]"],
  ["expectedOldestSlice","def expectedOldestSlice (_sample : Fin 1) : List Nat := "+lit(checked.literals.oldestCommonSlice)],
  ["oldestCentre","def oldestCentre (_sample : Fin 1) : Option Nat := "+(checked.literals.oldestInputCentre===null?"none":"some "+checked.literals.oldestInputCentre)],
  ["expectedPrefixes","def expectedPrefixes (_sample : Fin 1) : List (List Nat) :=\n  "+lit(sample.rows.slice().reverse().map(r=>r.slice(0,3)))],
  ["rowPrefixes","def rowPrefixes (sample : Fin 1) : List (List Nat) :=\n  (List.range 16).map fun r => (List.range 3).map (columns sample r)"]
 ].map(([name,body])=>({name,body}));
 const historyType=`∀ sample : Fin 1,
      (List.range 17).map (Lychrel196.orbit (seed sample))=forwardValues sample ∧
      Lychrel196.Palindrome (Lychrel196.orbit (seed sample) 16) ∧
      (List.range 16).all (fun k =>
        decide (¬ Lychrel196.Palindrome (Lychrel196.orbit (seed sample) k)))=true ∧
      seed sample≠196`;
 const canonicalType=`∀ (sample : Fin 1) (r : Nat) (_hr : r<16),
    Canonical (Lychrel196.orbit (seed sample) (15-r))
      (digit sample r) (sourceWidth sample r)`;
 const mapsResult=`(∀ r, 0<r → r<16 →
      carry (columns sample r) (sourceWidth sample r)=(growth sample).getD (r-1) 0) ∧
    (∀ r, 0<r → r<16 →
      nextWidth (columns sample r) (sourceWidth sample r)=sourceWidth sample (r-1)) ∧
    (∀ r, 0<r → r<16 → ∀ i, i<sourceWidth sample (r-1) →
      nextColumns (columns sample r) (sourceWidth sample r) i=columns sample (r-1) i)`;
 const centreResult=bounded=>`sourceWidth sample 0=currentWidth sample ∧
    sourceWidth sample 15/2=midpoint sample ∧
    (List.range (currentWidth sample)).map (columns sample 0)=sampleWord sample ∧
    (${bounded?"∀ i : Fin 113, i.val<currentWidth sample →\n      columns sample 0 i.val=0 ∨ columns sample 0 i.val=11":"∀ i, i<currentWidth sample →\n      columns sample 0 i=0 ∨ columns sample 0 i=11"}) ∧
    carry (columns sample 0) (currentWidth sample)=1 ∧
    sourceStates sample (commonCut sample)=expectedCommonCutStates sample ∧
    sourceStates sample (midpoint sample)=expectedMidpointStates sample ∧
    (List.range (sourceWidth sample 15-2*commonCut sample)).map
      (fun j => columns sample 15 (commonCut sample+j))=expectedOldestSlice sample ∧
    inputCenter (sourceWidth sample 15) (columns sample 15)=oldestCentre sample ∧
    Terminal (actualState (sourceWidth sample 15) (columns sample 15) (midpoint sample))
      (oldestCentre sample)`;
 const prefixesType=`∀ sample : Fin 1,
    rowPrefixes sample=expectedPrefixes sample ∧
    (rowPrefixes sample).all (fun w =>
      decide (lookupC Agent124.FwdW3.fset (wordCode w)=some 0))=true`;
 const publicTypes=[
  {name:"exact_ordinary_history",type:historyType},
  {name:"exact_canonical_rows",type:canonicalType},
  {name:"exact_fifteen_maps",type:"∀ (sample : Fin 1),\n    "+mapsResult},
  {name:"exact_word_and_centre",type:"∀ (sample : Fin 1),\n    "+centreResult(false)},
  {name:"exact_forward_prefixes",type:prefixesType}
 ];
 const theoremText=`
theorem exact_ordinary_history :
    ${historyType} := by
  decide +kernel

private theorem checked_rows :
    ∀ (sample : Fin 1) (r : Fin 16),
      0<sourceWidth sample r.val ∧ sourceWidth sample r.val≤113 ∧
      (∀ i : Fin 113, digit sample r.val i.val≤9) ∧
      0<digit sample r.val (sourceWidth sample r.val-1) ∧
      value (digit sample r.val) (sourceWidth sample r.val)=
        Lychrel196.orbit (seed sample) (15-r.val) := by
  decide +kernel

theorem exact_canonical_rows (sample : Fin 1) (r : Nat) (hr : r<16) :
    Canonical (Lychrel196.orbit (seed sample) (15-r))
      (digit sample r) (sourceWidth sample r) := by
  have h := checked_rows sample ⟨r,hr⟩
  refine ⟨h.1,?_,h.2.2.2.1,h.2.2.2.2⟩
  intro i hi
  exact h.2.2.1 ⟨i,Nat.lt_of_lt_of_le hi h.2.1⟩

private theorem checked_carries :
    ∀ (sample : Fin 1) (r : Fin 15),
      carry (columns sample (r.val+1)) (sourceWidth sample (r.val+1))=
        (growth sample).getD r.val 0 ∧
      nextWidth (columns sample (r.val+1)) (sourceWidth sample (r.val+1))=
        sourceWidth sample r.val := by
  decide +kernel

private theorem checked_maps :
    ∀ (sample : Fin 1) (r : Fin 15) (i : Fin 113),
      i.val<sourceWidth sample r.val →
      nextColumns (columns sample (r.val+1)) (sourceWidth sample (r.val+1)) i.val=
        columns sample r.val i.val := by
  decide +kernel

theorem exact_fifteen_maps (sample : Fin 1) :
    ${mapsResult} := by
  refine ⟨?_,?_,?_⟩
  · intro r hr0 hr16
    have h := checked_carries sample ⟨r-1,by omega⟩
    have he : r-1+1=r := by omega
    simpa only [he] using h.1
  · intro r hr0 hr16
    have h := checked_carries sample ⟨r-1,by omega⟩
    have he : r-1+1=r := by omega
    simpa only [he] using h.2
  · intro r hr0 hr16 i hi
    have hw := (checked_rows sample ⟨r-1,by omega⟩).2.1
    have hiBound : i<113 := Nat.lt_of_lt_of_le hi hw
    have h := checked_maps sample ⟨r-1,by omega⟩ ⟨i,hiBound⟩ hi
    have he : r-1+1=r := by omega
    simpa only [he] using h

private theorem checked_word_and_centre :
    ∀ sample : Fin 1,
    ${centreResult(true)} := by
  decide +kernel

theorem exact_word_and_centre (sample : Fin 1) :
    ${centreResult(false)} := by
  rcases checked_word_and_centre sample with
    ⟨hw0,hmid,hword,hbinary,hcarry,hcommon,hstates,hslice,hinput,hterminal⟩
  refine ⟨hw0,hmid,hword,?_,hcarry,hcommon,hstates,hslice,hinput,hterminal⟩
  intro i hi
  have hw := (checked_rows sample ⟨0,by decide⟩).2.1
  rw [hw0] at hw
  have hiBound : i<113 := Nat.lt_of_lt_of_le hi hw
  exact hbinary ⟨i,hiBound⟩ hi

theorem exact_forward_prefixes :
    ${prefixesType} := by
  decide +kernel
`;
 const imports="import P196.Direct196Overflow.AZeroFullColumns\nimport P196.Agent124ForwardInvariant.A124W3Tree";
 const opens="open DecimalDigits FoldedDecimal Agent107.FoldedTransducer\nopen Agent124.CodeCert SevenColumn.Certificate",prints=publicTypes.map(p=>"#print axioms "+N+"."+p.name).join("\n");
 const source=`${imports}

/-!
SOURCE_ONLY_UNCOMPILED.
An exact ordinary fifteen-map realization of tail0110 at m51, the k=0 base of the32-column cycle.
The supplied108-digit seed first reaches a palindrome at step16.
All16 canonical rows,15 complete own-width maps, both actual-State
slices, the true oldest midpoint and16 original FwdW3 lookups
refer to that same seed. The oldest common-cut slice is [14,14];
its true-midpoint inputCenter is none. This seed is not196.
No actual196 entry, numerical clock hypothesis, graph-language
coverage or resolution of P196 is asserted.
-/
namespace ${N}
${opens}
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

${definitions.map(d=>d.body).join("\n")}
${theoremText}
${prints}
end ${N}
`;
 const audit=`import P196.Direct196Overflow.BOddGapElevenFifteenPumpBase
${opens}
open ${N}
set_option autoImplicit false
set_option Elab.async false

${publicTypes.map(p=>"example : "+p.type+" :=\n  @"+N+"."+p.name).join("\n\n")}

${prints}
`;
 return{source,audit,definitions,publicTypes,namespace:N};
}
