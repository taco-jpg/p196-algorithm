import P196.Boundaries.Seam152.LapCharge.LapCharge
import P196.Boundaries.Seam76.LiteralBridge.CarryCountCuts
import P196.Boundaries.Seam76.ArbitraryWidthCharge.Width

namespace N228MassEncoding

open N228Construction N152LapCharge
open N76LiteralBridge.CarryCountCuts
open N76LiteralBridge.AlternatingCharge

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem offset_compatible (t : Nat) : phaseOffset t % 9 = offset t := by
  have h : ∀ i : Fin 76, phaseOffset i.val % 9 = offset i.val := by decide
  simpa only [phaseOffset, offset, Nat.mod_mod] using
    h ⟨t % 76, Nat.mod_lt _ (by decide)⟩

/-- The existing physical mass law propagated through every original edge.
The root mass is unrestricted; the three seam laps remain independent. -/
theorem first228_mass_rows (Q : Nat → List Nat) (h : First228 Q)
    (t : Nat) (ht : t < 228) :
    ((Q t).sum : Int) % 9 = advance t ((Q 0).sum : Int) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hn : t < 228 := by omega
    have hs := first228_exact_mass Q h t hn
    have hi := ih hn
    have ho := offset_compatible t
    simp only [phaseMass, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt ht] at hs
    simp only [advance]
    omega

private theorem sum_bounded (Q : List Nat) (h : ∀ x ∈ Q, x ≤ 18) :
    Q.sum ≤ 18 * Q.length := by
  induction Q with
  | nil => simp
  | cons a A ih =>
    have ha : a ≤ 18 := h a (by simp)
    have hA := ih (fun x hx => h x (by simp only [List.mem_cons]; exact Or.inr hx))
    simp only [List.sum_cons, List.length_cons]
    omega

/-- One shared unrestricted root residue and bounded unsigned quotients
encode all mass rows. Width64 specializes the quotient type to Fin129. -/
theorem first228_mass_encoding (Q : Nat → List Nat) (h : First228 Q) :
    ∃ r : Fin 9, (r.val : Int) = ((Q 0).sum : Int) % 9 ∧
      ∀ t, t < 228 → ∃ q : Fin (2 * (Q 0).length + 1),
        ((Q t).sum : Int) = advance t (r.val : Int) + 9 * (q.val : Int) := by
  let r : Fin 9 := ⟨(Q 0).sum % 9, Nat.mod_lt _ (by decide)⟩
  have hr : (r.val : Int) = ((Q 0).sum : Int) % 9 := by dsimp [r]
  refine ⟨r, hr, ?_⟩
  intro t ht
  have hs := first228_mass_rows Q h t ht
  have hb := sum_bounded (Q t) (first228_seams_bounded Q h t ht)
  have hw := first228_width Q h t ht
  rw [hw] at hb
  have hm : advance t ((Q 0).sum : Int) = advance t (r.val : Int) := by
    rw [advance_mod t ((Q 0).sum : Int), hr]
  rw [hm] at hs
  let q : Nat := (Q t).sum / 9
  have hq : q < 2 * (Q 0).length + 1 := by dsimp [q]; omega
  refine ⟨⟨q, hq⟩, ?_⟩
  change ((Q t).sum : Int) = advance t (r.val : Int) + 9 * (q : Int)
  dsimp [q]
  omega

#print axioms first228_mass_rows
#print axioms first228_mass_encoding

end N228MassEncoding
