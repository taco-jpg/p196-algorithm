import P196.Actual196SourceNineE8ConstrainedEighthExclusions

/-!
Four SAME-parent ninth-column roots have a complete finite inverse tree.
The ten exact rows and nine edges have maximum rank three. Nine rows
come unchanged from the saved bounded ninth-prefix exploration; the one
previously unexpanded terminal is the new empty row. Both predecessor
modes and the exceptional source-nine/terminal-carry rules are retained.
The width-nine proof object and actual soundness instantiate the existing
accepted width-eight pattern, with zero independent framework credit.
The other twenty candidate ninth roots and the broad stopped frontier
remain unclassified. No additional actual age or entrance is assumed.
-/
namespace Actual196C2BOneHNineParentNinthSmall

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn Direct196Overflow
open Actual196FourteenSourceEighteenZeroReturn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def BreaksNineOuterReflection (p : List Nat) : Prop :=
  p.getD 0 0 ≠ p.getD 8 0

inductive NineAncestorDead : List Nat → Prop
  | step {p : List Nat}
      (reflection : BreaksNineOuterReflection p)
      (previous : ∀ q : List Nat, q ∈ prefixPredecessors p → NineAncestorDead q) :
      NineAncestorDead p

def excludedNinthRoots : List (List Nat) :=
  [[9,14,11,5,4,5,9,11,10],[9,14,11,5,4,5,9,11,11],[9,14,11,5,4,5,9,11,12],[9,14,11,5,4,5,9,11,13]]

private theorem dead000 : NineAncestorDead [1,4,6,5,7,15,5,8,13] := by
  apply NineAncestorDead.step
  · unfold BreaksNineOuterReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [1,4,6,5,7,15,5,8,13] = [] := by
      decide +kernel
    rw [htable] at hq
    exact False.elim (List.not_mem_nil hq)

private theorem dead001 : NineAncestorDead [2,8,12,10,15,10,11,17,6] := by
  apply NineAncestorDead.step
  · unfold BreaksNineOuterReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [2,8,12,10,15,10,11,17,6] = [[1,4,6,5,7,15,5,8,13]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead000

private theorem dead002 : NineAncestorDead [4,17,5,2,12,2,4,15,14] := by
  apply NineAncestorDead.step
  · unfold BreaksNineOuterReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [4,17,5,2,12,2,4,15,14] = [[2,8,12,10,15,10,11,17,6]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead001

private theorem dead003 : NineAncestorDead [9,14,11,5,4,5,9,11,10] := by
  apply NineAncestorDead.step
  · unfold BreaksNineOuterReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [9,14,11,5,4,5,9,11,10] = [[4,17,5,2,12,2,4,15,14]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead002

private theorem dead004 : NineAncestorDead [2,8,12,10,15,10,11,17,7] := by
  apply NineAncestorDead.step
  · unfold BreaksNineOuterReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [2,8,12,10,15,10,11,17,7] = [[1,4,6,5,7,15,5,8,13]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead000

private theorem dead005 : NineAncestorDead [4,17,5,2,12,2,4,15,15] := by
  apply NineAncestorDead.step
  · unfold BreaksNineOuterReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [4,17,5,2,12,2,4,15,15] = [[2,8,12,10,15,10,11,17,7]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead004

private theorem dead006 : NineAncestorDead [9,14,11,5,4,5,9,11,11] := by
  apply NineAncestorDead.step
  · unfold BreaksNineOuterReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [9,14,11,5,4,5,9,11,11] = [[4,17,5,2,12,2,4,15,15]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead005

private theorem dead007 : NineAncestorDead [9,14,11,5,4,5,9,11,12] := by
  apply NineAncestorDead.step
  · unfold BreaksNineOuterReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [9,14,11,5,4,5,9,11,12] = [[4,17,5,2,12,2,4,15,15]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead005

private theorem dead008 : NineAncestorDead [4,17,5,2,12,2,4,15,16] := by
  apply NineAncestorDead.step
  · unfold BreaksNineOuterReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [4,17,5,2,12,2,4,15,16] = [[2,8,12,10,15,10,11,17,7]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead004

private theorem dead009 : NineAncestorDead [9,14,11,5,4,5,9,11,13] := by
  apply NineAncestorDead.step
  · unfold BreaksNineOuterReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [9,14,11,5,4,5,9,11,13] = [[4,17,5,2,12,2,4,15,16]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead008

theorem excluded_ninth_roots_dead (p : List Nat) (hp : p ∈ excludedNinthRoots) :
    NineAncestorDead p := by
  simp only [excludedNinthRoots,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact dead003
  · exact dead006
  · exact dead007
  · exact dead009

private theorem actual_nine_nonreflection_width
    (t L : Nat) (d : Nat → Nat) (p : List Nat)
    (hL : 9≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 9=p)
    (hbad : BreaksNineOuterReflection p) : 10≤L := by
  by_cases hlarge : 10≤L
  · exact hlarge
  · have hLeq : L=9 := by omega
    have ha := canonical_admissible _ _ _ hd
    have hs0 := ha.2.2.2.1 0 (by omega)
    have h0 := congrArg (fun s : List Nat => s.getD 0 0) hp
    have h8 := congrArg (fun s : List Nat => s.getD 8 0) hp
    change columnSum d L 0=p.getD 0 0 at h0
    change columnSum d L 8=p.getD 8 0 at h8
    have hi0 : L-1-0=8 := by omega
    rw [hi0,h0,h8] at hs0
    exact False.elim (hbad hs0)

private theorem actual_nine_predecessor
    (t L : Nat) (d : Nat → Nat) (p : List Nat)
    (hL : 10≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 9=p) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ 9≤K ∧
      wordPrefix (columnSum e K) 9 ∈ prefixPredecessors p := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hmap⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : nextWidth q K≤K+1 := by unfold nextWidth; split <;> omega
  have hK : 9≤K := by omega
  have hcols : wordPrefix (nextColumns q K) 9=wordPrefix (columnSum d L) 9 := by
    change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,
      nextColumns q K 3,nextColumns q K 4,nextColumns q K 5,
      nextColumns q K 6,nextColumns q K 7,nextColumns q K 8]=
      [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4,columnSum d L 5,
      columnSum d L 6,columnSum d L 7,columnSum d L 8]
    rw [hmap 0 (by omega),hmap 1 (by omega),hmap 2 (by omega),
      hmap 3 (by omega),hmap 4 (by omega),hmap 5 (by omega),
      hmap 6 (by omega),hmap 7 (by omega),hmap 8 (by omega)]
  have hmem := actual_mem_prefixPredecessors q K 9 ha (by decide) hK
  rw [hcols,hp] at hmem
  exact ⟨e,K,he,hK,hmem⟩

theorem nine_ancestor_dead_actual_impossible {p : List Nat} (hdead : NineAncestorDead p) :
    ∀ (t L : Nat) (d : Nat → Nat), 9≤L →
      Canonical (orbit 196 t) d L →
      wordPrefix (columnSum d L) 9=p → False := by
  induction hdead with
  | @step p hbad _hprevious ih =>
    intro t L d hL hd hp
    have hL10 := actual_nine_nonreflection_width t L d p hL hd hp hbad
    obtain ⟨e,K,he,hK,hmem⟩ := actual_nine_predecessor t L d p hL10 hd hp
    exact ih (wordPrefix (columnSum e K) 9) hmem (t-1) K e hK he rfl

theorem actual_hnine_parent_zero_zero_ninth_small
    (t L x : Nat) (d : Nat → Nat)
    (hL : 9≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 9=[9,14,11,5,4,5,9,11,x])
    (hx : (1≤x ∧ x≤4) ∨ (10≤x ∧ x≤13)) : x≤4 := by
  rcases hx with hsmall | hlarge
  · exact hsmall.2
  · have hcases : x=10 ∨ x=11 ∨ x=12 ∨ x=13 := by omega
    have hmem : [9,14,11,5,4,5,9,11,x] ∈ excludedNinthRoots := by
      rcases hcases with rfl | rfl | rfl | rfl <;>
        simp only [excludedNinthRoots,List.mem_cons,List.not_mem_nil,or_false] <;>
        decide
    exact False.elim
      (nine_ancestor_dead_actual_impossible
        (excluded_ninth_roots_dead _ hmem) t L d hL hd hp)

#print axioms excluded_ninth_roots_dead
#print axioms nine_ancestor_dead_actual_impossible
#print axioms actual_hnine_parent_zero_zero_ninth_small

end Actual196C2BOneHNineParentNinthSmall
