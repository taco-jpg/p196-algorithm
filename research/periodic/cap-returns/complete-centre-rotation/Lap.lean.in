import FiniteTrial

/-! One partial deterministic map between shortest rec0 centres.
It is computed by the same ten successive guarded extractions as trial. -/
namespace Rec0Rotation
open Agent120.Neutral LatticeBand P8UniversalPump

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 350000

def Lap (C D : List Nat) := sweep C 10 = (D,true)

theorem lap_unique {C D E : List Nat} (hd : Lap C D) (he : Lap C E) : D = E :=
  congrArg Prod.fst (hd.symm.trans he)

theorem sweep_prefix (C : List Nat) (n : Nat) (h : (sweep C n).2 = true)
    (k : Nat) (hk : k ≤ n) : (sweep C k).2 = true := by
  induction n with
  | zero =>
    rw [show k = 0 by omega]
    rfl
  | succ n ih =>
    by_cases he : k = n+1
    · exact he.symm ▸ h
    rw [sweep] at h
    simp only [Bool.and_eq_true] at h
    exact ih h.1 (by omega)

theorem sweep_restart {C X : List Nat} {a : Nat} (ha : a%10 = 0)
    (hx : sweep C a = (X,true)) (k : Nat) :
    sweep C (a+k) = sweep X k := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    have hg : gain (a+k+1) = gain (k+1) := by
      unfold gain
      split <;> split <;> first | rfl | omega
    rw [Nat.add_succ,sweep,ih,sweep,hg]

theorem trial_closed (C : List Nat) : trial C = true ↔ sweep C 30 = (C,true) := by
  have he : 1 + gain (29+1) = 2 := by decide
  rw [show (30:Nat) = 29+1 by decide,sweep,he]
  simp only [trial,Prod.mk.injEq,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨hb,hz⟩
    rw [hz,strip_frame]
    exact ⟨rfl,hb,rfl⟩
  · rintro ⟨hx,hb,hz⟩
    exact ⟨hb,hz.trans (congrArg (frame 2) hx)⟩

theorem sweep_pair (Y : List Nat × Bool) (h : Y.2 = true) :
    Y = (Y.1,true) := by
  cases Y with
  | mk X b =>
    change b = true at h
    subst b
    rfl

theorem trial_laps (C : List Nat) :
    trial C = true ↔ ∃ D E, Lap C D ∧ Lap D E ∧ Lap E C := by
  rw [trial_closed]
  constructor
  · intro ht
    have hs : (sweep C 30).2 = true := congrArg Prod.snd ht
    have h10 : sweep C 10 = ((sweep C 10).1,true) :=
      sweep_pair _ (sweep_prefix C 30 hs 10 (by decide))
    have h20 : sweep C 20 = ((sweep C 20).1,true) :=
      sweep_pair _ (sweep_prefix C 30 hs 20 (by decide))
    exact ⟨(sweep C 10).1,(sweep C 20).1,h10,
      (sweep_restart (a:=10) (by decide) h10 10).symm.trans h20,
      (sweep_restart (a:=20) (by decide) h20 10).symm.trans ht⟩
  · rintro ⟨D,E,hd,he,hc⟩
    have h20 : sweep C 20 = (E,true) :=
      (sweep_restart (a:=10) (by decide) hd 10).trans he
    exact (sweep_restart (a:=20) (by decide) h20 10).trans hc

theorem lap_target {C D : List Nat} (h : Lap C D) :
    Bounded D ∧ D.reverse = D := by
  have he := sweep_valid C 10 (congrArg Prod.snd h) 9 (by decide)
  rw [show (9:Nat)+1 = 10 by decide,h] at he
  exact bare_target he

theorem lap_length {C D : List Nat} (h : Lap C D) : D.length = C.length := by
  have he := sweep_valid C 10 (congrArg Prod.snd h)
  have hl (k : Nat) (hk : k ≤ 10) :
      (sweep C k).1.length + 40*(k/10) = C.length + 4*k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have ha := congrArg List.length (he k hk)
      rw [run_length,frame_length] at ha
      specialize ih (by omega)
      unfold gain at ha
      split at ha <;> omega
  have hx := hl 10 (by decide)
  rw [h] at hx
  simp only at hx
  omega

end Rec0Rotation
