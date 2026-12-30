import P196.Boundaries.Seam76.WidthFourExclusion.WidthFourBlock00
import P196.Boundaries.Seam76.WidthFourExclusion.WidthFourBlock01
import P196.Boundaries.Seam76.WidthFourExclusion.WidthFourBlock02
import P196.Boundaries.Seam76.WidthFourExclusion.WidthFourBlock03
import P196.Boundaries.Seam76.WidthFourExclusion.WidthFourBlock04
import P196.Boundaries.Seam76.WidthFourExclusion.WidthFourBlock05
import P196.Boundaries.Seam76.WidthFourExclusion.WidthFourBlock06
import P196.Boundaries.Seam76.WidthFourExclusion.WidthFourBlock07
import P196.Boundaries.Seam76.WidthFourExclusion.WidthFourBlock08
import P196.Boundaries.Seam76.WidthFourExclusion.WidthFourBlock09
import P196.Boundaries.Seam76.WidthFourExclusion.WidthFourBlock10
import P196.Boundaries.Seam76.WidthFourExclusion.WidthFourBlock11
import P196.Boundaries.Seam76.WidthFourExclusion.WidthFourBlock12
import P196.Boundaries.Seam76.WidthFourExclusion.WidthFourBlock13
import P196.Boundaries.Seam76.WidthFourExclusion.WidthFourBlock14
import P196.Boundaries.Seam76.WidthFourExclusion.WidthFourBlock15
import P196.Boundaries.Seam76.WidthFourExclusion.WidthFourBlock16
import P196.Boundaries.Seam76.WidthFourExclusion.WidthFourBlock17
import P196.Boundaries.Seam76.WidthFourExclusion.WidthFourBlock18

namespace N76Construction.WidthFour

open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift

set_option Elab.async false

theorem all_seeds_rejected (a b c d : Fin 19) :
    execute 0 7 [a.val, b.val, c.val, d.val] = none := by
  have ha := a.isLt
  have hc : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 ∨ a.val = 4 ∨ a.val = 5 ∨ a.val = 6 ∨ a.val = 7 ∨ a.val = 8 ∨ a.val = 9 ∨ a.val = 10 ∨ a.val = 11 ∨ a.val = 12 ∨ a.val = 13 ∨ a.val = 14 ∨ a.val = 15 ∨ a.val = 16 ∨ a.val = 17 ∨ a.val = 18 := by omega
  rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · simpa only [h] using block00 b c d
  · simpa only [h] using block01 b c d
  · simpa only [h] using block02 b c d
  · simpa only [h] using block03 b c d
  · simpa only [h] using block04 b c d
  · simpa only [h] using block05 b c d
  · simpa only [h] using block06 b c d
  · simpa only [h] using block07 b c d
  · simpa only [h] using block08 b c d
  · simpa only [h] using block09 b c d
  · simpa only [h] using block10 b c d
  · simpa only [h] using block11 b c d
  · simpa only [h] using block12 b c d
  · simpa only [h] using block13 b c d
  · simpa only [h] using block14 b c d
  · simpa only [h] using block15 b c d
  · simpa only [h] using block16 b c d
  · simpa only [h] using block17 b c d
  · simpa only [h] using block18 b c d

private theorem four_coefficients (q : List Nat) (hlen : q.length = 4) :
    ∃ a b c d : Nat, q = [a, b, c, d] := by
  rcases q with _ | ⟨a, q⟩
  · simp at hlen
  rcases q with _ | ⟨b, q⟩
  · simp at hlen
  rcases q with _ | ⟨c, q⟩
  · simp at hlen
  rcases q with _ | ⟨d, q⟩
  · simp at hlen
  have hq : q = [] := by
    apply List.eq_nil_of_length_eq_zero
    simp only [List.length_cons] at hlen
    omega
  subst q
  exact ⟨a, b, c, d, rfl⟩

/-- The exact original phase0 width-four seam cannot accept all seven
physical transitions0..6. No projected model or independent carry premise
appears in this statement. -/
theorem width_four_seven_steps_impossible (Q : Nat → List Nat)
    (hw : (Q 0).length = 4)
    (hE : ∀ t, t < 7 →
      mwedgeOK 10 (localEdge t (Q t) (Q (t + 1))) = true) : False := by
  have hb : ∀ v ∈ Q 0, v ≤ 18 :=
    ((accepted_iff_nextSeam 0 (by decide) (Q 0) (Q 1)).mp
      (hE 0 (by decide))).1.1
  obtain ⟨a, b, c, d, hq⟩ := four_coefficients (Q 0) hw
  have ha : a < 19 := by have h := hb a (by simp [hq]); omega
  have hb' : b < 19 := by have h := hb b (by simp [hq]); omega
  have hc : c < 19 := by have h := hb c (by simp [hq]); omega
  have hd : d < 19 := by have h := hb d (by simp [hq]); omega
  have hn := all_seeds_rejected ⟨a, ha⟩ ⟨b, hb'⟩ ⟨c, hc⟩ ⟨d, hd⟩
  have he := seven_steps_execute Q hw hE
  rw [hq, hn] at he
  contradiction

theorem no_first76_width_four (Q : Nat → List Nat)
    (hw : (Q 0).length = 4)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) : False := by
  apply width_four_seven_steps_impossible Q hw
  intro t ht
  have h0 : t < 76 := by omega
  have h1 : t + 1 < 76 := by omega
  simpa only [edge, localEdge, Nat.mod_eq_of_lt h0, Nat.mod_eq_of_lt h1]
    using hE t h0

end N76Construction.WidthFour

#print axioms N76Construction.WidthFour.all_seeds_rejected
#print axioms N76Construction.WidthFour.width_four_seven_steps_impossible
#print axioms N76Construction.WidthFour.no_first76_width_four
