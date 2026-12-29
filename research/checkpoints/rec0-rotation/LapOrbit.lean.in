import Lap

/-! Physical 80-step transport at each positive reserve, together with
a pointwise test for shorter returns on the same input list. -/
namespace Rec0Rotation
open Agent120.Neutral LatticeBand P8UniversalPump

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 350000

theorem lap_actual {C D : List Nat} (h : Lap C D) (hb : Bounded C)
    (q : Nat) (hq : 1 ≤ q) :
    wordIter 80 (template 0 q C) = template 0 (q+1) D := by
  have he := sweep_valid C 10 (congrArg Prod.snd h)
  have hsrc (k : Nat) (hk : k ≤ 10) : Bounded (sweep C k).1 := by
    cases k with
    | zero => exact hb
    | succ k => exact (bare_target (he k hk)).1
  have step (k : Nat) (hk : k ≤ 10) :
      wordIter (8*k) (template 0 q C) = template 0 (q+k/10) (sweep C k).1 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hstep := (bare_edge_iff (hsrc k (by omega)) (q+k/10-1) _ _).mpr (he k hk)
      have hg : q+k/10 + gain (k+1) = q+(k+1)/10 := by
        unfold gain
        split <;> omega
      rw [show q+k/10-1+1 = q+k/10 by omega,hg] at hstep
      rw [Nat.mul_succ,wordIter_add,ih (by omega)]
      exact hstep
  have hx := step 10 (by decide)
  rw [h] at hx
  exact hx

theorem trial_actual {C : List Nat} (ht : trial C = true) (q : Nat) (hq : 1 ≤ q) :
    wordIter 240 (template 0 q C) = template 0 (q+3) C := by
  obtain ⟨D,E,hd,he,hc⟩ := (trial_laps C).mp ht
  rw [show (240:Nat) = 80+80+80 by decide,wordIter_add,wordIter_add,
    lap_actual hd (lap_target hc).1 q hq,
    lap_actual he (lap_target hd).1 (q+1) (by omega),
    lap_actual hc (lap_target he).1 (q+1+1) (by omega)]

def Three (C D E : List Nat) : Prop :=
  Lap C D ∧ Lap D E ∧ Lap E C ∧ C ≠ D ∧ D ≠ E ∧ E ≠ C

theorem trial_split (C : List Nat) :
    trial C = true ↔ Lap C C ∨ ∃ D E, Three C D E := by
  rw [trial_laps]
  constructor
  · rintro ⟨D,E,hd,he,hc⟩
    by_cases hcd : C = D
    · subst D
      exact Or.inl hd
    have hde : D ≠ E := by
      intro h
      subst E
      exact hcd (lap_unique hc he)
    have hec : E ≠ C := by
      intro h
      subst E
      exact hcd (lap_unique hc hd)
    exact Or.inr ⟨D,E,hd,he,hc,hcd,hde,hec⟩
  · rintro (h | ⟨D,E,hd,he,hc,_⟩)
    · exact ⟨C,C,h,h,h⟩
    · exact ⟨D,E,hd,he,hc⟩

theorem three_no_short {C D E : List Nat} (h : Three C D E)
    (q : Nat) (hq : 1 ≤ q) :
    wordIter 80 (template 0 q C) ≠ template 0 (q+1) C ∧
    wordIter 160 (template 0 q C) ≠ template 0 (q+2) C := by
  obtain ⟨hd,he,hc,hcd,_,hec⟩ := h
  have h1 := lap_actual hd (lap_target hc).1 q hq
  have h2 := lap_actual he (lap_target hd).1 (q+1) (by omega)
  rw [show (160:Nat) = 80+80 by decide,wordIter_add,h1,h2]
  exact ⟨fun h => hcd (template_injective_core _ _ h.symm),
    fun h => hec (template_injective_core _ _ h)⟩

end Rec0Rotation
