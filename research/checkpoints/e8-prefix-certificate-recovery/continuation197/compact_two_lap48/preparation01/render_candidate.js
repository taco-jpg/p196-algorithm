function renderTwoLap48Candidate(candidate) {
  if (!candidate || !Array.isArray(candidate.rows) || candidate.rows.length !== 3)
    throw Error("Expected three original lap rows at times 0, 80, 160");
  const rows = candidate.rows;
  for (const row of rows) {
    if (!Array.isArray(row) || row.length !== 48 ||
        row.some(x => !Number.isSafeInteger(x) || x < 0 || x > 18) ||
        row.some((x,i) => x !== row[row.length-1-i]))
      throw Error("Each actual row must be symmetric width48 with coefficients0..18");
  }
  const eq = (a,b) => a.length === b.length && a.every((x,i) => x === b[i]);
  if (!eq(rows[0],rows[2]) || eq(rows[0],rows[1]))
    throw Error("Requires C160=C0 and C80!=C0");
  const list = row => "[" + row.join(", ") + "]";
  const source = [
    "import CompactArbitraryCycle",
    "namespace Root197TwoLap48",
    "open Agent120.Neutral LatticeBand P8UniversalPump Rec0Rotation",
    "open Rec0Rotation.CompactArbitraryCycle",
    "set_option autoImplicit false",
    "set_option Elab.async false",
    "set_option maxRecDepth 100000",
    "set_option maxHeartbeats 0",
    "def firstCore : List Nat := " + list(rows[0]),
    "def secondCore : List Nat := " + list(rows[1]),
    "def cycleRows (j : Nat) : List Nat := if j = 1 then secondCore else firstCore",
    "theorem witness : compactCycleCheck 0 2 cycleRows = true := by decide +kernel",
    "theorem first_lap_distinct : (compactRun 0 firstCore 80).1 ≠ firstCore := by",
    "  have he := (compactCycleCheck_iff 0 2 cycleRows).mp witness",
    "  have h0 : (compactRun 0 firstCore 80).1 = secondCore := by",
    "    simpa [cycleRows] using (he.2.2 0 (by omega)).2",
    "  have hd : secondCore ≠ firstCore := by decide +kernel",
    "  rw [h0]",
    "  exact hd",
    "theorem seed (q : Nat) (hq : 160 ≤ q) :",
    "    0 < val 10 (template 0 q (replaceCore 0 periodicDonor firstCore)) ∧",
    "      Lychrel 10 (val 10 (template 0 q (replaceCore 0 periodicDonor firstCore))) ∧",
    "      wordIter 160 (template 0 q (replaceCore 0 periodicDonor firstCore)) =",
    "        template 0 (q+2) (replaceCore 0 periodicDonor firstCore) := by",
    "  have hs := compactCycleCheck_seed (u := 0) (k := 2) (F := cycleRows)",
    "    (by omega) witness q (by omega)",
    "  simpa [cycleRows] using hs",
    "#print axioms witness",
    "#print axioms first_lap_distinct",
    "#print axioms seed",
    "end Root197TwoLap48",
    ""
  ].join("\n");
  const audit = [
    "import Candidate",
    "open Agent120.Neutral LatticeBand P8UniversalPump Rec0Rotation",
    "open Rec0Rotation.CompactArbitraryCycle Root197TwoLap48",
    "example : compactCycleCheck 0 2 cycleRows = true := witness",
    "example : (compactRun 0 firstCore 80).1 ≠ firstCore := first_lap_distinct",
    "example (q : Nat) (hq : 160 ≤ q) :",
    "    0 < val 10 (template 0 q (replaceCore 0 periodicDonor firstCore)) ∧",
    "      Lychrel 10 (val 10 (template 0 q (replaceCore 0 periodicDonor firstCore))) ∧",
    "      wordIter 160 (template 0 q (replaceCore 0 periodicDonor firstCore)) =",
    "        template 0 (q+2) (replaceCore 0 periodicDonor firstCore) :=",
    "  Root197TwoLap48.seed q hq",
    "#print axioms Root197TwoLap48.witness",
    "#print axioms Root197TwoLap48.first_lap_distinct",
    "#print axioms Root197TwoLap48.seed",
    ""
  ].join("\n");
  return {source,audit};
}
