import P196.Actual196NongrowthAdjacency.MixedPrefix101710.Inverse
import P196.Actual196NongrowthAdjacency.IncomingPredecessorPrefix

namespace P196.Actual196NongrowthAdjacency.MixedPrefix101710
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction
open P196.Actual196NongrowthAdjacency.IncomingPredecessorPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- No temporal carry condition is imposed on the original source. -/
theorem no_four_step_prefix (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) :
    ¬ Prefix (iterPairs q L 4).2 (iterPairs q L 4).1 10 17 10 := by
  intro hp
  have h3 := prefix_ten_seventeen_ten_inverse
    (iterPairs q L 3).2 (iterPairs q L 3).1 (iterPairs_admissible q L 3 ha) hp
  have h2 := prefix_five_eight_fifteen_inverse
    (iterPairs q L 2).2 (iterPairs q L 2).1 (iterPairs_admissible q L 2 ha) h3.2
  have h1 := prefix_two_fourteen_seven_inverse
    (iterPairs q L 1).2 (iterPairs q L 1).1 (iterPairs_admissible q L 1 ha) h2.2
  have hb := output_outer_one_next_bound q L ha h1.2.1 h1.2.2.1
  have hs : nextColumns q L 1 = 7 := h1.2.2.2.1
  have ht : nextColumns q L 2 = 3 := h1.2.2.2.2
  omega

theorem numeric_four_step_no_prefix (n : Nat) (hn : 0 < n)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n 4) d L) :
    ¬ Prefix (columnSum d L) L 10 17 10 := by
  obtain ⟨e, W, he⟩ := canonical_exists n hn
  let q := columnSum e W
  have ha : Admissible W q := NormalizationBridge.canonical_admissible n e W he
  obtain ⟨f, hf, hrep⟩ := iterPairs_representation n e q W 4 he (fun _ _ => rfl)
  intro hp
  exact no_four_step_prefix q W ha
    ((represented_prefix_iff (orbit n 4) f d (iterPairs q W 4).2
      (iterPairs q W 4).1 L 10 17 10 hf hd hrep).mpr hp)

theorem numeric_after_four_no_prefix (n t : Nat) (hn : 0 < n) (ht : 4 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L) :
    ¬ Prefix (columnSum d L) L 10 17 10 := by
  have hs : t-4+4 = t := by omega
  have he := LychrelCertificates.orbit_add n (t-4) 4
  rw [hs] at he
  have hcan : Canonical (orbit (orbit n (t-4)) 4) d L := by
    rw [← he]
    exact hd
  exact numeric_four_step_no_prefix (orbit n (t-4)) (orbit_positive n hn _) d L hcan

theorem actual196_after_four_no_prefix (t : Nat) (ht : 4 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit 196 t) d L) :
    ¬ Prefix (columnSum d L) L 10 17 10 :=
  numeric_after_four_no_prefix 196 t (by decide) ht d L hd

#print axioms no_four_step_prefix
#print axioms numeric_four_step_no_prefix
#print axioms numeric_after_four_no_prefix
#print axioms actual196_after_four_no_prefix
end P196.Actual196NongrowthAdjacency.MixedPrefix101710
