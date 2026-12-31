import CompactArbitraryCycle

/-! Original two-lap certificate interface for the width48 positive search.
No coefficient vector or successful computation is supplied by this module. -/
namespace Rec0Rotation.CompactTwoLapCandidate
open Agent120.Neutral LatticeBand P8UniversalPump
open Rec0Rotation.CompactArbitraryCycle

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def twoLapRows (C D : List Nat) (j : Nat) : List Nat :=
  if j = 1 then D else C

def twoLap48Check (C D : List Nat) : Bool :=
  decide (C.length = 48 ∧ D.length = 48 ∧ C ≠ D) &&
    compactCycleCheck 0 2 (twoLapRows C D)

private theorem checked_cycle {C D : List Nat}
    (h : twoLap48Check C D = true) :
    compactCycleCheck 0 2 (twoLapRows C D) = true := by
  simp only [twoLap48Check, Bool.and_eq_true] at h
  exact h.2

theorem twoLap48Check_iff (C D : List Nat) :
    twoLap48Check C D = true ↔
      C.length = 48 ∧ D.length = 48 ∧ C ≠ D ∧
      (compactRun 0 C 80).2 = true ∧
      (compactRun 0 C 80).1 = D ∧
      (compactRun 0 D 80).2 = true ∧
      (compactRun 0 D 80).1 = C := by
  unfold twoLap48Check
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hC,hD,hne⟩,hcycle⟩
    have he := (compactCycleCheck_iff 0 2 (twoLapRows C D)).mp hcycle
    have h0 := he.2.2 0 (by omega)
    have h1 := he.2.2 1 (by omega)
    have h0' : (compactRun 0 C 80).2 = true ∧
        (compactRun 0 C 80).1 = D := by
      simpa [twoLapRows] using h0
    have h1' : (compactRun 0 D 80).2 = true ∧
        (compactRun 0 D 80).1 = C := by
      simpa [twoLapRows] using h1
    exact ⟨hC,hD,hne,h0'.1,h0'.2,h1'.1,h1'.2⟩
  · rintro ⟨hC,hD,hne,h0f,h0r,h1f,h1r⟩
    refine ⟨⟨hC,hD,hne⟩,(compactCycleCheck_iff 0 2 (twoLapRows C D)).mpr ?_⟩
    refine ⟨by omega,by simp [twoLapRows],?_⟩
    intro j hj
    have hjc : j = 0 ∨ j = 1 := by omega
    rcases hjc with hj0 | hj1
    · subst j
      simpa [twoLapRows] using And.intro h0f h0r
    · subst j
      simpa [twoLapRows] using And.intro h1f h1r

theorem twoLap48Check_return {C D : List Nat}
    (h : twoLap48Check C D = true) (q : Nat) (hq : 1 ≤ q) :
    wordIter 160 (template 0 q (replaceCore 0 periodicDonor C)) =
      template 0 (q+2) (replaceCore 0 periodicDonor C) := by
  have hr := compactCycleCheck_return (u := 0) (k := 2)
    (F := twoLapRows C D) (by omega) (checked_cycle h) q hq
  simpa [twoLapRows] using hr

theorem twoLap48Check_seed {C D : List Nat}
    (h : twoLap48Check C D = true) (q : Nat) (hq : 160 ≤ q) :
    0 < val 10 (template 0 q (replaceCore 0 periodicDonor C)) ∧
      Lychrel 10 (val 10 (template 0 q (replaceCore 0 periodicDonor C))) ∧
      wordIter 160 (template 0 q (replaceCore 0 periodicDonor C)) =
        template 0 (q+2) (replaceCore 0 periodicDonor C) := by
  have hs := compactCycleCheck_seed (u := 0) (k := 2)
    (F := twoLapRows C D) (by omega) (checked_cycle h) q (by omega)
  simpa [twoLapRows] using hs

#print axioms twoLap48Check_iff
#print axioms twoLap48Check_return
#print axioms twoLap48Check_seed
end Rec0Rotation.CompactTwoLapCandidate
