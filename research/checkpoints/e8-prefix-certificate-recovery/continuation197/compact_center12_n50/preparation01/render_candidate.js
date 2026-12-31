function renderCenter12N50Candidate(candidate) {
  if (!candidate || !Array.isArray(candidate.rows) || candidate.rows.length !== 4)
    throw Error("Expected four actual lap rows at times0,80,160,240");
  const rows=candidate.rows;
  for (const row of rows)
    if (!Array.isArray(row) || row.length!==50 ||
        row.some(x=>!Number.isSafeInteger(x)||x<0||x>18) ||
        row.some((x,i)=>x!==row[row.length-1-i]))
      throw Error("Every actual lap row must be symmetric width50 with coefficients0..18");
  const eq=(a,b)=>a.length===b.length&&a.every((x,i)=>x===b[i]);
  if(!eq(rows[0],rows[3])||eq(rows[0],rows[1])||eq(rows[0],rows[2])||eq(rows[1],rows[2]))
    throw Error("Requires C240=C0 and three pairwise distinct lap rows");
  if(rows[0][24]!==4||rows[1][24]!==2||rows[2][24]!==5)
    throw Error("Exact selected center phases0,80,160 are required");
  const list=row=>"["+row.join(", ")+"]";
  const source=[
    "import CompactArbitraryCycle",
    "namespace Root197Center12N50",
    "open Agent120.Neutral LatticeBand P8UniversalPump Rec0Rotation",
    "open Rec0Rotation.CompactArbitraryCycle",
    "set_option autoImplicit false",
    "set_option Elab.async false",
    "set_option maxRecDepth 100000",
    "set_option maxHeartbeats 0",
    "def firstCore : List Nat := "+list(rows[0]),
    "def secondCore : List Nat := "+list(rows[1]),
    "def thirdCore : List Nat := "+list(rows[2]),
    "def cycleRows (j : Nat) : List Nat :=",
    "  if j=1 then secondCore else if j=2 then thirdCore else firstCore",
    "def expectedCenter (t : Nat) : List Nat :=",
    "  match t%12 with",
    "  | 0 => [4,4] | 1 => [8] | 2 => [16] | 3 => [12,12]",
    "  | 4 => [5,5] | 5 => [10] | 6 => [2] | 7 => [10,10]",
    "  | 8 => [2,2] | 9 => [4] | 10 => [10] | _ => [2,2]",
    "def actualCenter (t : Nat) : List Nat :=",
    "  let C := (compactRun 0 firstCore t).1",
    "  let w := (expectedCenter t).length",
    "  (C.drop ((C.length-w)/2)).take w",
    "theorem witness : compactCycleCheck 0 3 cycleRows=true := by decide +kernel",
    "theorem core_data :",
    "    firstCore.length=50 ∧ firstCore.reverse=firstCore ∧",
    "    secondCore.length=50 ∧ secondCore.reverse=secondCore ∧",
    "    thirdCore.length=50 ∧ thirdCore.reverse=thirdCore := by decide +kernel",
    "theorem three_cores_distinct :",
    "    firstCore≠secondCore ∧ firstCore≠thirdCore ∧ secondCore≠thirdCore := by",
    "  decide +kernel",
    "theorem head25_six :",
    "    (compactRun 0 firstCore 25).1.head?=some 6 := by decide +kernel",
    "theorem complete_center_trace :",
    "    ∀ t : Fin 241, actualCenter t.val=expectedCenter t.val := by decide +kernel",
    "theorem seed (q : Nat) (hq : 240≤q) :",
    "    0 < val 10 (template 0 q (replaceCore 0 periodicDonor firstCore)) ∧",
    "      Lychrel 10 (val 10 (template 0 q (replaceCore 0 periodicDonor firstCore))) ∧",
    "      wordIter 240 (template 0 q (replaceCore 0 periodicDonor firstCore)) =",
    "        template 0 (q+3) (replaceCore 0 periodicDonor firstCore) := by",
    "  have hs := compactCycleCheck_seed (u:=0) (k:=3) (F:=cycleRows)",
    "    (by omega) witness q (by omega)",
    "  simpa [cycleRows] using hs",
    "#print axioms witness",
    "#print axioms core_data",
    "#print axioms three_cores_distinct",
    "#print axioms head25_six",
    "#print axioms complete_center_trace",
    "#print axioms seed",
    "end Root197Center12N50",""
  ].join("\n");
  const audit=[
    "import Candidate",
    "open Agent120.Neutral LatticeBand P8UniversalPump Rec0Rotation",
    "open Rec0Rotation.CompactArbitraryCycle Root197Center12N50",
    "set_option autoImplicit false",
    "set_option Elab.async false",
    "example : compactCycleCheck 0 3 cycleRows=true := witness",
    "example :",
    "    firstCore.length=50 ∧ firstCore.reverse=firstCore ∧",
    "    secondCore.length=50 ∧ secondCore.reverse=secondCore ∧",
    "    thirdCore.length=50 ∧ thirdCore.reverse=thirdCore := core_data",
    "example : firstCore≠secondCore ∧ firstCore≠thirdCore ∧ secondCore≠thirdCore :=",
    "  three_cores_distinct",
    "example : (compactRun 0 firstCore 25).1.head?=some 6 := head25_six",
    "example : ∀ t : Fin 241, actualCenter t.val=expectedCenter t.val :=",
    "  complete_center_trace",
    "example (q : Nat) (hq : 240≤q) :",
    "    0 < val 10 (template 0 q (replaceCore 0 periodicDonor firstCore)) ∧",
    "      Lychrel 10 (val 10 (template 0 q (replaceCore 0 periodicDonor firstCore))) ∧",
    "      wordIter 240 (template 0 q (replaceCore 0 periodicDonor firstCore)) =",
    "        template 0 (q+3) (replaceCore 0 periodicDonor firstCore) :=",
    "  Root197Center12N50.seed q hq",
    "#print axioms Root197Center12N50.witness",
    "#print axioms Root197Center12N50.core_data",
    "#print axioms Root197Center12N50.three_cores_distinct",
    "#print axioms Root197Center12N50.head25_six",
    "#print axioms Root197Center12N50.complete_center_trace",
    "#print axioms Root197Center12N50.seed",""
  ].join("\n");
  return {source,audit};
}
