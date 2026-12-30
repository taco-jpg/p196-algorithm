import CoreClosing

namespace Rec0Rotation
open Agent120.Neutral LatticeBand P8UniversalPump

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def donorPort (u t : Nat) : W20Spatial.Port :=
  record (t%8) (place (t/8+1) (t%8)+u) (run periodicDonor (t%8))

def compactStep (t : Nat) (p : W20Spatial.Port) (C : List Nat) : List Nat :=
  let D := (norm 10 C p.lo).1
  pairs (if t%4=0 then D.tail else if t%2=0 then D++[p.delay] else D)

def compactOK (t : Nat) (p : W20Spatial.Port) (C : List Nat) : Bool :=
  let R := norm 10 C p.lo
  decide (R.2 = p.hi) && (if t%4=0 then decide (R.1.head? = some p.delay) else true)

theorem compactStep_eq (u t : Nat) (C : List Nat) :
    compactStep t (donorPort u t) C = coreTimeStep u t C := by
  simp only [compactStep,donorPort,record,coreTimeStep,coreNext,coreDigits,
    show t%8%4=t%4 by omega,show t%8%2=t%2 by omega]

theorem compactOK_iff (u t : Nat) (C : List Nat) :
    compactOK t (donorPort u t) C = true ↔ coreTimeOK u t C := by
  simp only [compactOK,donorPort,record,coreTimeOK,coreCompatible,coreDigits,
    Bool.and_eq_true,decide_eq_true_eq,show t%8%4=t%4 by omega]
  by_cases h : t%4=0
  · simp [h]
  · simp [h]

def compactRun (u : Nat) (C : List Nat) : Nat → List Nat × Bool
  | 0 => (C,true)
  | t+1 =>
    let prior := compactRun u C t
    let p := donorPort u t
    (compactStep t p prior.1, prior.2 && compactOK t p prior.1)

theorem compactRun_fst (u : Nat) (C : List Nat) (t : Nat) :
    (compactRun u C t).1 = coreOrbit u C t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [compactRun,compactStep_eq,ih,coreOrbit]

theorem compactRun_snd (u : Nat) (C : List Nat) (t : Nat) :
    (compactRun u C t).2 = true ↔ ∀ j, j < t → coreTimeOK u j (coreOrbit u C j) := by
  induction t with
  | zero => simp [compactRun]
  | succ t ih =>
    rw [compactRun,Bool.and_eq_true,ih,compactRun_fst,compactOK_iff]
    constructor
    · rintro ⟨h,h'⟩ j hj
      by_cases he : j=t
      · subst j; exact h'
      · exact h j (by omega)
    · intro h
      exact ⟨fun j hj => h j (by omega),h t (by omega)⟩

def compactCheck (u : Nat) (C : List Nat) : Bool :=
  let R := compactRun u C 80
  R.2 && decide (R.1 = C)

theorem compactCheck_iff (u : Nat) (C : List Nat) :
    compactCheck u C = true ↔ coreCheck u C := by
  rw [compactCheck,Bool.and_eq_true,decide_eq_true_eq,compactRun_fst,compactRun_snd]
  unfold coreCheck
  constructor
  · rintro ⟨h,hc⟩
    exact ⟨fun t => h t.val t.isLt,hc⟩
  · rintro ⟨h,hc⟩
    exact ⟨fun j hj => h ⟨j,hj⟩,hc⟩

theorem compact_seed {u : Nat} {C : List Nat} (hu : u ≤ 19)
    (h : compactCheck u C = true) (q : Nat) (hq : 1 ≤ q) :
    0 < val 10 (template 0 q (replaceCore u periodicDonor C)) ∧
    Lychrel 10 (val 10 (template 0 q (replaceCore u periodicDonor C))) ∧
    wordIter 80 (template 0 q (replaceCore u periodicDonor C)) =
      template 0 (q+1) (replaceCore u periodicDonor C) :=
  periodic_core_seed hu ((compactCheck_iff u C).mp h) q hq

end Rec0Rotation
