/* Deterministic text generation from the exact051a ordinary_samples.json. No Lean execution. */
function buildFourteenOrdinary(samples) {
  const N="Direct196Overflow.BOddGapElevenFourteenOrdinary";
  const choose=vals=>`  if sample.val=0 then\n  ${vals[0]}\n  else if sample.val=1 then\n  ${vals[1]}\n  else\n  ${vals[2]}`;
  const lit=x=>JSON.stringify(x);
  const state=(c,h)=>`⟨${h},${Math.floor(c%4/2)},${c%2},${Math.floor(c%64/4)-1},${c>=64?"true":"false"}⟩`;
  const definitions=[
    ["parameter",`def parameter (sample : Fin 3) : Nat :=\n  if sample.val=0 then 21 else if sample.val=1 then 29 else 17`],
    ["currentWidth",`def currentWidth (sample : Fin 3) : Nat := 2*parameter sample+11`],
    ["midpoint",`def midpoint (sample : Fin 3) : Nat := parameter sample+3`],
    ["growth",`def growth (sample : Fin 3) : List Nat :=\n${choose(samples.map(s=>lit(s.growth)))}`],
    ["forwardValues",`def forwardValues (sample : Fin 3) : List Nat :=\n${choose(samples.map(s=>"["+s.numbers.join(",")+"]"))}`],
    ["seed",`def seed (sample : Fin 3) : Nat := (forwardValues sample).getD 0 0`],
    ["digitRows",`/-- Current-first rows at the same seed's times14,13,...,0. -/\ndef digitRows (sample : Fin 3) : List (List Nat) :=\n${choose(samples.map(s=>lit(s.numbers.slice(0,15).reverse().map(n=>Array.from(n).reverse().map(Number)))))}`],
    ["digit",`def digit (sample : Fin 3) (r i : Nat) : Nat :=\n  ((digitRows sample).getD r []).getD i 0`],
    ["sourceWidth",`def sourceWidth (sample : Fin 3) (r : Nat) : Nat :=\n  (${choose(samples.map(s=>lit(s.numbers.slice(0,15).reverse().map(n=>n.length)))).trim()}).getD r 0`],
    ["columns",`def columns (sample : Fin 3) (r : Nat) : Nat → Nat :=\n  columnSum (digit sample r) (sourceWidth sample r)`],
    ["sampleWord",`def sampleWord (sample : Fin 3) : List Nat :=\n  [11,11]++List.replicate (parameter sample) 0++\n    [11,11,11,0,11,11,11]++List.replicate (parameter sample) 0++[11,11]`],
    ["sourceStates",`def sourceStates (sample : Fin 3) (n : Nat) : List State :=\n  (List.range 14).map fun r =>\n    actualState (sourceWidth sample (r+1)) (columns sample (r+1)) n`],
    ["expectedCutStates",`def expectedCutStates (sample : Fin 3) : List State :=\n${choose(samples.map(s=>"["+s.states[s.cut].map((c,j)=>state(c,s.growth[j])).join(",")+"]"))}`],
    ["oldestCentre",`/-- Exact oldest input centre: odd0, even empty, and odd14. -/\ndef oldestCentre (sample : Fin 3) : Option Nat :=\n  if sample.val=0 then some 0 else if sample.val=1 then none else some 14`],
    ["expectedPrefixes",`def expectedPrefixes (sample : Fin 3) : List (List Nat) :=\n${choose(samples.map(s=>lit(s.rows.slice().reverse().map(r=>r.slice(0,3)))))}`],
    ["rowPrefixes",`def rowPrefixes (sample : Fin 3) : List (List Nat) :=\n  (List.range 15).map fun r => (List.range 3).map (columns sample r)`]
  ].map(([name,body])=>({name,body}));
  const historyType=`∀ sample : Fin 3,
      (List.range 16).map (Lychrel196.orbit (seed sample))=forwardValues sample ∧
      Lychrel196.Palindrome (Lychrel196.orbit (seed sample) 15) ∧
      (List.range 15).all (fun k =>
        decide (¬ Lychrel196.Palindrome (Lychrel196.orbit (seed sample) k)))=true ∧
      seed sample≠196`;
  const canonicalType=`∀ (sample : Fin 3) (r : Nat) (_hr : r<15),
    Canonical (Lychrel196.orbit (seed sample) (14-r))
      (digit sample r) (sourceWidth sample r)`;
  const mapsResult=`(∀ r, 0<r → r<15 →
      carry (columns sample r) (sourceWidth sample r)=(growth sample).getD (r-1) 0) ∧
    (∀ r, 0<r → r<15 →
      nextWidth (columns sample r) (sourceWidth sample r)=sourceWidth sample (r-1)) ∧
    (∀ r, 0<r → r<15 → ∀ i, i<sourceWidth sample (r-1) →
      nextColumns (columns sample r) (sourceWidth sample r) i=columns sample (r-1) i)`;
  const centreResult=(bounded)=>`sourceWidth sample 0=currentWidth sample ∧
    sourceWidth sample 14=2*midpoint sample+1-(growth sample).getD 13 0 ∧
    sourceWidth sample 14/2=midpoint sample ∧
    (List.range (currentWidth sample)).map (columns sample 0)=sampleWord sample ∧
    (${bounded?"∀ i : Fin 69, i.val<currentWidth sample →\n      columns sample 0 i.val=0 ∨ columns sample 0 i.val=11":"∀ i, i<currentWidth sample →\n      columns sample 0 i=0 ∨ columns sample 0 i=11"}) ∧
    carry (columns sample 0) (currentWidth sample)=1 ∧
    sourceStates sample (midpoint sample)=expectedCutStates sample ∧
    (List.range 5).map (fun i => columns sample 0 (midpoint sample+i))=
      [11,11,0,11,11] ∧
    inputCenter (sourceWidth sample 14) (columns sample 14)=oldestCentre sample ∧
    Terminal (actualState (sourceWidth sample 14) (columns sample 14) (midpoint sample))
      (oldestCentre sample)`;
  const prefixesType=`∀ sample : Fin 3,
    rowPrefixes sample=expectedPrefixes sample ∧
    (rowPrefixes sample).all (fun w =>
      decide (lookupC Agent124.FwdW3.fset (wordCode w)=some 0))=true`;
  const publicTypes=[
    {name:"exact_ordinary_history",type:historyType},
    {name:"exact_canonical_rows",type:canonicalType},
    {name:"exact_fourteen_maps",type:`∀ (sample : Fin 3),\n    ${mapsResult}`},
    {name:"exact_word_and_centre",type:`∀ (sample : Fin 3),\n    ${centreResult(false)}`},
    {name:"exact_forward_prefixes",type:prefixesType}
  ];
  const theoremText = `
theorem exact_ordinary_history :
    ${historyType} := by
  decide +kernel

private theorem checked_rows :
    ∀ (sample : Fin 3) (r : Fin 15),
      0<sourceWidth sample r.val ∧ sourceWidth sample r.val≤69 ∧
      (∀ i : Fin 69, digit sample r.val i.val≤9) ∧
      0<digit sample r.val (sourceWidth sample r.val-1) ∧
      value (digit sample r.val) (sourceWidth sample r.val)=
        Lychrel196.orbit (seed sample) (14-r.val) := by
  decide +kernel

theorem exact_canonical_rows (sample : Fin 3) (r : Nat) (hr : r<15) :
    Canonical (Lychrel196.orbit (seed sample) (14-r))
      (digit sample r) (sourceWidth sample r) := by
  have h := checked_rows sample ⟨r,hr⟩
  refine ⟨h.1,?_,h.2.2.2.1,h.2.2.2.2⟩
  intro i hi
  exact h.2.2.1 ⟨i,Nat.lt_of_lt_of_le hi h.2.1⟩

private theorem checked_carries :
    ∀ (sample : Fin 3) (r : Fin 14),
      carry (columns sample (r.val+1)) (sourceWidth sample (r.val+1))=
        (growth sample).getD r.val 0 ∧
      nextWidth (columns sample (r.val+1)) (sourceWidth sample (r.val+1))=
        sourceWidth sample r.val := by
  decide +kernel

private theorem checked_maps :
    ∀ (sample : Fin 3) (r : Fin 14) (i : Fin 69),
      i.val<sourceWidth sample r.val →
      nextColumns (columns sample (r.val+1)) (sourceWidth sample (r.val+1)) i.val=
        columns sample r.val i.val := by
  decide +kernel

theorem exact_fourteen_maps (sample : Fin 3) :
    ${mapsResult} := by
  refine ⟨?_,?_,?_⟩
  · intro r hr0 hr15
    have h := checked_carries sample ⟨r-1,by omega⟩
    have he : r-1+1=r := by omega
    simpa only [he] using h.1
  · intro r hr0 hr15
    have h := checked_carries sample ⟨r-1,by omega⟩
    have he : r-1+1=r := by omega
    simpa only [he] using h.2
  · intro r hr0 hr15 i hi
    have hw := (checked_rows sample ⟨r-1,by omega⟩).2.1
    have hi69 : i<69 := Nat.lt_of_lt_of_le hi hw
    have h := checked_maps sample ⟨r-1,by omega⟩ ⟨i,hi69⟩ hi
    have he : r-1+1=r := by omega
    simpa only [he] using h

private theorem checked_word_and_centre :
    ∀ sample : Fin 3,
    ${centreResult(true)} := by
  decide +kernel

theorem exact_word_and_centre (sample : Fin 3) :
    ${centreResult(false)} := by
  rcases checked_word_and_centre sample with
    ⟨hw0,hw14,hmid,hword,hbinary,hcarry,hstates,hcentre,hinput,hterminal⟩
  refine ⟨hw0,hw14,hmid,hword,?_,hcarry,hstates,hcentre,hinput,hterminal⟩
  intro i hi
  have hw := (checked_rows sample ⟨0,by decide⟩).2.1
  rw [hw0] at hw
  have hi69 : i<69 := Nat.lt_of_lt_of_le hi hw
  exact hbinary ⟨i,hi69⟩ hi

theorem exact_forward_prefixes :
    ${prefixesType} := by
  decide +kernel
`;
  const imports=`import P196.Direct196Overflow.AZeroFullColumns
import P196.Agent124ForwardInvariant.A124W3Tree`;
  const opens=`open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Agent124.CodeCert SevenColumn.Certificate`;
  const print=publicTypes.map(p=>`#print axioms ${N}.${p.name}`).join("\n");
  const source=`${imports}

/-!
SOURCE_ONLY_UNCOMPILED.
Three complete ordinary fourteen-map realizations: tail010 at m21,
tail011 at m29, and tail100 at m17. Each first reaches a palindrome at
step15. All fifteen canonical rows, fourteen full own-width maps and
midpoint States are tied to the same supplied ordinary seed.
The oldest centre is respectively some0, none and some14.
None of these seeds is196. This source makes no graph-coverage claim.
-/
namespace ${N}
${opens}
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

${definitions.map(d=>d.body).join("\n")}
${theoremText}
${print}
end ${N}
`;
  const audit=`import P196.Direct196Overflow.BOddGapElevenFourteenOrdinary
${opens}
open ${N}
set_option autoImplicit false
set_option Elab.async false

${publicTypes.map(p=>`example : ${p.type} :=\n  @${N}.${p.name}`).join("\n\n")}

${print}
`;
  return {source,audit,definitions,publicTypes,namespace:N};
}
