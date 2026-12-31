function renderFreeCenterN50Head8Candidate(candidate) {
  if (!candidate || !Array.isArray(candidate.rows) || candidate.rows.length !== 4)
    throw Error("Expected four actual lap rows at times0,80,160,240");
  const rows=candidate.rows;
  for (const row of rows)
    if (!Array.isArray(row) || row.length!==50 ||
        row.some(x=>!Number.isSafeInteger(x)||x<0||x>18) ||
        row.some((x,i)=>x!==row[row.length-1-i]))
      throw Error("Every actual lap row must be symmetric width50 with coefficients0..18");
  const eq=(a,b)=>a.length===b.length&&a.every((x,i)=>x===b[i]);
  if(!eq(rows[0],rows[3]))
    throw Error("Requires exact C240=C0; lower-period returns are permitted");
  const list=row=>"["+row.join(", ")+"]";
  const source=[
    "import CompactArbitraryCycle",
    "namespace Root197FreeCenterN50Head8",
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
    "theorem witness : compactCycleCheck 0 3 cycleRows=true := by decide +kernel",
    "theorem core_data :",
    "    firstCore.length=50 ∧ firstCore.reverse=firstCore ∧",
    "    secondCore.length=50 ∧ secondCore.reverse=secondCore ∧",
    "    thirdCore.length=50 ∧ thirdCore.reverse=thirdCore := by decide +kernel",
    "theorem head25_eight :",
    "    (compactRun 0 firstCore 25).1.head?=some 8 := by decide +kernel",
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
    "#print axioms head25_eight",
    "#print axioms seed",
    "end Root197FreeCenterN50Head8",""
  ].join("\n");
  const audit=[
    "import Candidate",
    "open Agent120.Neutral LatticeBand P8UniversalPump Rec0Rotation",
    "open Rec0Rotation.CompactArbitraryCycle Root197FreeCenterN50Head8",
    "set_option autoImplicit false",
    "set_option Elab.async false",
    "example : compactCycleCheck 0 3 cycleRows=true := witness",
    "example :",
    "    firstCore.length=50 ∧ firstCore.reverse=firstCore ∧",
    "    secondCore.length=50 ∧ secondCore.reverse=secondCore ∧",
    "    thirdCore.length=50 ∧ thirdCore.reverse=thirdCore := core_data",
    "example : (compactRun 0 firstCore 25).1.head?=some 8 := head25_eight",
    "example (q : Nat) (hq : 240≤q) :",
    "    0 < val 10 (template 0 q (replaceCore 0 periodicDonor firstCore)) ∧",
    "      Lychrel 10 (val 10 (template 0 q (replaceCore 0 periodicDonor firstCore))) ∧",
    "      wordIter 240 (template 0 q (replaceCore 0 periodicDonor firstCore)) =",
    "        template 0 (q+3) (replaceCore 0 periodicDonor firstCore) :=",
    "  Root197FreeCenterN50Head8.seed q hq",
    "#print axioms Root197FreeCenterN50Head8.witness",
    "#print axioms Root197FreeCenterN50Head8.core_data",
    "#print axioms Root197FreeCenterN50Head8.head25_eight",
    "#print axioms Root197FreeCenterN50Head8.seed",""
  ].join("\n");
  return {source,audit};
}
