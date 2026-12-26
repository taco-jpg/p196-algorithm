import P196.Boundaries.Seam76.CycleLift.BorderData
import P196.Boundaries.V3Junctions.JunctionClosure.Step

/-! Exact normalization of the original N76 junction into its moving border
and its 18-coefficient seam.  All carry ports below are actual normalization
outputs; no independent carry choices or projected model are assumed. -/
namespace N76CycleLift

open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11

def seamLow (t : Nat) (Q : List Nat) : List Nat × Nat :=
  norm 10 Q (lowInlet t)

def seamHigh (t : Nat) (Q : List Nat) : List Nat × Nat :=
  norm 10 Q.reverse (highInlet t 0)

theorem seamLow_length (t : Nat) (Q : List Nat) :
    (seamLow t Q).1.length = Q.length := norm_length 10 Q _

theorem seamHigh_length (t : Nat) (Q : List Nat) :
    (seamHigh t Q).1.length = Q.length := by
  simpa only [seamHigh, List.length_reverse] using
    norm_length 10 Q.reverse (highInlet t 0)

theorem seamLow_exit_le (t : Nat) (Q : List Nat)
    (hQ : ∀ v ∈ Q, v ≤ 18) : (seamLow t Q).2 ≤ 1 :=
  norm_carry_le_one 10 (by decide) Q _ hQ (lowInlet_le t)

theorem seamHigh_exit_le (t : Nat) (Q : List Nat)
    (hQ : ∀ v ∈ Q, v ≤ 18) : (seamHigh t Q).2 ≤ 1 :=
  norm_carry_le_one 10 (by decide) Q.reverse _
    (fun v hv => hQ v (List.mem_reverse.mp hv)) (highInlet_le t 0 (by decide))

theorem seamLow_shift76 (t : Nat) (Q : List Nat) :
    seamLow (t + 76) Q = seamLow t Q := by
  simp only [seamLow, lowInlet_shift76]

theorem seamHigh_shift76 (t : Nat) (Q : List Nat) :
    seamHigh (t + 76) Q = seamHigh t Q := by
  simp only [seamHigh, highInlet_shift76 t 0 0 (by decide) (by decide)]

theorem actual_background (t : Nat) (Q : List Nat)
    (hJ : ∀ v ∈ junction (pieces t) Q, v ≤ 18) :
    MWHyp 10 (pieces t).B (pieces t).U (junction (pieces t) Q)
      (pieces t).V (pieces t).C := by
  exact V3JunctionClosure.background_hyp t _ hJ

theorem actual_growth (t : Nat) (Q : List Nat)
    (hJ : ∀ v ∈ junction (pieces t) Q, v ≤ 18) :
    mwGam 10 (pieces t).B (pieces t).U (junction (pieces t) Q)
      (pieces t).V (pieces t).C = growth t := by
  exact (V3JunctionClosure.nonjunction_checks t _ hJ).1

/-- The reverse seam is entered through the actual full-junction exit. Its
boundedness is proved before the fixed-background port independence is used. -/
theorem actual_high_port (t : Nat) (Q : List Nat)
    (hJ : ∀ v ∈ junction (pieces t) Q, v ≤ 18) :
    (norm 10 (pieces t).right.reverse
      (mwcVb 10 (pieces t).B (pieces t).U (junction (pieces t) Q)
        (pieces t).V (pieces t).C)).2 = highInlet t 0 := by
  have he := (actual_background t Q hJ).eJ_le
  exact highInlet_independent t
    (mweJ 10 (pieces t).B (pieces t).U (junction (pieces t) Q)) he

/-- Complete raw junction output, before cutting its fixed-width central
window.  Both transient and steady reverse normalizations are retained. -/
theorem nextJ_border_factorization (t : Nat) (Q : List Nat)
    (hJ : ∀ v ∈ junction (pieces t) Q, v ≤ 18) :
    mwNextJ 10 (pieces t).B (pieces t).U (junction (pieces t) Q)
      (pieces t).V (pieces t).C =
    List.zipWith (· + ·)
      (lowBefore t ++ ((seamLow t Q).1 ++ lowAfter t (seamLow t Q).2))
      (highBefore t (seamHigh t Q).2 ++
        ((seamHigh t Q).1.reverse ++ highAfter t (seamLow t Q).2)) := by
  have hp := actual_high_port t Q hJ
  simp only [junction] at hp
  have hg := actual_growth t Q hJ
  have hlow : mweJ 10 (pieces t).B (pieces t).U (junction (pieces t) Q) =
      (norm 10 (pieces t).right (seamLow t Q).2).2 := by
    simp only [mweJ, junction, norm_append, seamLow, lowInlet]
  have hdlo : mwDJ 10 (pieces t).B (pieces t).U (junction (pieces t) Q) =
      (norm 10 (pieces t).left (mwcU 10 (pieces t).B (pieces t).U)).1 ++
        ((seamLow t Q).1 ++ (norm 10 (pieces t).right (seamLow t Q).2).1) := by
    simp only [mwDJ, junction, norm_append, seamLow, lowInlet, List.append_assoc]
  have hdhi : mwDJb 10 (pieces t).B (pieces t).U (junction (pieces t) Q)
      (pieces t).V (pieces t).C =
      (norm 10 (pieces t).right.reverse
        (mwcVb 10 (pieces t).B (pieces t).U (junction (pieces t) Q)
          (pieces t).V (pieces t).C)).1 ++
        ((seamHigh t Q).1 ++
          (norm 10 (pieces t).left.reverse (seamHigh t Q).2).1) := by
    simp only [mwDJb, junction, List.reverse_append, norm_append, hp, seamHigh]
  have hhi : mweJb 10 (pieces t).B (pieces t).U (junction (pieces t) Q)
      (pieces t).V (pieces t).C =
      (norm 10 (pieces t).left.reverse (seamHigh t Q).2).2 := by
    simp only [mweJb, junction, List.reverse_append, norm_append, hp, seamHigh]
  simp only [mwNextJ, hg, mwMlo, mwMhi, hdlo, hdhi, mwXUb1, mwYUb,
    mwcUb, hhi, mwXV1, mwYVb, mwcVb, mweC, mwcV, hlow,
    lowBefore, highBefore, lowAfter, highAfter, List.reverse_append,
    List.append_assoc]

#print axioms seamLow_length
#print axioms seamHigh_length
#print axioms seamLow_exit_le
#print axioms seamHigh_exit_le
#print axioms seamLow_shift76
#print axioms seamHigh_shift76
#print axioms actual_background
#print axioms actual_growth
#print axioms actual_high_port
#print axioms nextJ_border_factorization

end N76CycleLift
