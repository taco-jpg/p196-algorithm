import P196.Actual196FourteenSourceEighteenZeroReturnStructure
import P196.Agent104P620Witness.ActualPrefix

/-!
Seven newly constrained eight-column roots from the saved18-root exploration.
The finite certificate has17 distinct rows,13 predecessor occurrences and
maximum rank4. Both incoming modes, the source-nine overflow exception and
the final carry check remain in the original prefixPredecessors definition.
The width-eight proof-object and actual-soundness arguments instantiate the
accepted seven-column pattern from25d5e4df and6a3ccbe2; this is attributed
framework reuse with zero independent helper novelty. Only the new literal
eight-column rows and their actual applications are new research claims.
The remaining eleven constrained roots are not claimed impossible.
-/
namespace Actual196SourceNineE8ConstrainedEighthExclusions

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow SevenColumn
open Actual196FourteenSourceEighteenZeroReturn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def BreaksEightOuterReflection (p : List Nat) : Prop :=
  p.getD 0 0 ≠ p.getD 7 0 ∨ p.getD 1 0 ≠ p.getD 6 0

inductive EightAncestorDead : List Nat → Prop
  | step {p : List Nat}
      (reflection : BreaksEightOuterReflection p)
      (previous : ∀ q : List Nat, q ∈ prefixPredecessors p → EightAncestorDead q) :
      EightAncestorDead p

def excludedEighthRoots : List (List Nat) :=
  [[18,11,12,8,17,0,9,0],[18,11,12,8,17,0,18,0],[18,11,12,8,17,0,18,1],[18,11,12,8,17,0,18,9],[18,11,12,8,17,0,18,10],[18,11,12,17,8,0,18,0],[18,11,12,17,8,0,18,1]]

private theorem dead000 : EightAncestorDead [18,11,12,8,17,0,9,0] := by
  apply EightAncestorDead.step
  · unfold BreaksEightOuterReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [18,11,12,8,17,0,9,0] = [] := by
      decide +kernel
    rw [htable] at hq
    exact False.elim (List.not_mem_nil hq)

private theorem dead001 : EightAncestorDead [9,5,16,8,4,0,9,0] := by
  apply EightAncestorDead.step
  · unfold BreaksEightOuterReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [9,5,16,8,4,0,9,0] = [] := by
      decide +kernel
    rw [htable] at hq
    exact False.elim (List.not_mem_nil hq)

private theorem dead002 : EightAncestorDead [1,3,4,7,16,17,18,17] := by
  apply EightAncestorDead.step
  · unfold BreaksEightOuterReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [1,3,4,7,16,17,18,17] = [] := by
      decide +kernel
    rw [htable] at hq
    exact False.elim (List.not_mem_nil hq)

private theorem dead003 : EightAncestorDead [1,3,4,7,16,17,18,18] := by
  apply EightAncestorDead.step
  · unfold BreaksEightOuterReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [1,3,4,7,16,17,18,18] = [] := by
      decide +kernel
    rw [htable] at hq
    exact False.elim (List.not_mem_nil hq)

private theorem dead004 : EightAncestorDead [18,11,12,17,8,0,18,0] := by
  apply EightAncestorDead.step
  · unfold BreaksEightOuterReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [18,11,12,17,8,0,18,0] = [[9,5,16,8,4,0,9,0]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead001

private theorem dead005 : EightAncestorDead [18,11,12,17,8,0,18,1] := by
  apply EightAncestorDead.step
  · unfold BreaksEightOuterReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [18,11,12,17,8,0,18,1] = [[9,5,16,8,4,0,9,0]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead001

private theorem dead006 : EightAncestorDead [2,6,8,15,13,16,18,16] := by
  apply EightAncestorDead.step
  · unfold BreaksEightOuterReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [2,6,8,15,13,16,18,16] = [[1,3,4,7,16,17,18,17]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead002

private theorem dead007 : EightAncestorDead [2,6,8,15,13,16,18,17] := by
  apply EightAncestorDead.step
  · unfold BreaksEightOuterReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [2,6,8,15,13,16,18,17] = [[1,3,4,7,16,17,18,18]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead003

private theorem dead008 : EightAncestorDead [4,12,17,11,8,14,18,14] := by
  apply EightAncestorDead.step
  · unfold BreaksEightOuterReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [4,12,17,11,8,14,18,14] = [[2,6,8,15,13,16,18,16]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead006

private theorem dead009 : EightAncestorDead [4,12,17,11,8,14,18,16] := by
  apply EightAncestorDead.step
  · unfold BreaksEightOuterReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [4,12,17,11,8,14,18,16] = [[2,6,8,15,13,16,18,17]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead007

private theorem dead010 : EightAncestorDead [9,5,16,3,18,9,18,9] := by
  apply EightAncestorDead.step
  · unfold BreaksEightOuterReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [9,5,16,3,18,9,18,9] = [[4,12,17,11,8,14,18,14]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead008

private theorem dead011 : EightAncestorDead [9,5,16,3,18,9,18,10] := by
  apply EightAncestorDead.step
  · unfold BreaksEightOuterReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [9,5,16,3,18,9,18,10] = [[4,12,17,11,8,14,18,14]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead008

private theorem dead012 : EightAncestorDead [9,5,16,3,18,9,18,14] := by
  apply EightAncestorDead.step
  · unfold BreaksEightOuterReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [9,5,16,3,18,9,18,14] = [[4,12,17,11,8,14,18,16]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead009

private theorem dead013 : EightAncestorDead [18,11,12,8,17,0,18,0] := by
  apply EightAncestorDead.step
  · unfold BreaksEightOuterReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [18,11,12,8,17,0,18,0] = [[9,5,16,3,18,9,18,9]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead010

private theorem dead014 : EightAncestorDead [18,11,12,8,17,0,18,1] := by
  apply EightAncestorDead.step
  · unfold BreaksEightOuterReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [18,11,12,8,17,0,18,1] = [[9,5,16,3,18,9,18,10]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead011

private theorem dead015 : EightAncestorDead [18,11,12,8,17,0,18,9] := by
  apply EightAncestorDead.step
  · unfold BreaksEightOuterReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [18,11,12,8,17,0,18,9] = [[9,5,16,3,18,9,18,14]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead012

private theorem dead016 : EightAncestorDead [18,11,12,8,17,0,18,10] := by
  apply EightAncestorDead.step
  · unfold BreaksEightOuterReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [18,11,12,8,17,0,18,10] = [[9,5,16,3,18,9,18,14]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead012

theorem excluded_eighth_roots_dead (p : List Nat) (hp : p ∈ excludedEighthRoots) :
    EightAncestorDead p := by
  simp only [excludedEighthRoots,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact dead000
  · exact dead013
  · exact dead014
  · exact dead015
  · exact dead016
  · exact dead004
  · exact dead005

private theorem actual_eight_nonreflection_width
    (t L : Nat) (d : Nat → Nat) (p : List Nat)
    (hL : 8≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 8=p)
    (hbad : BreaksEightOuterReflection p) : 9≤L := by
  by_cases hlarge : 9≤L
  · exact hlarge
  · have hLeq : L=8 := by omega
    have ha := canonical_admissible _ _ _ hd
    have hs0 := ha.2.2.2.1 0 (by omega)
    have hs1 := ha.2.2.2.1 1 (by omega)
    have h0 := congrArg (fun s : List Nat => s.getD 0 0) hp
    have h1 := congrArg (fun s : List Nat => s.getD 1 0) hp
    have h6 := congrArg (fun s : List Nat => s.getD 6 0) hp
    have h7 := congrArg (fun s : List Nat => s.getD 7 0) hp
    change columnSum d L 0=p.getD 0 0 at h0
    change columnSum d L 1=p.getD 1 0 at h1
    change columnSum d L 6=p.getD 6 0 at h6
    change columnSum d L 7=p.getD 7 0 at h7
    have hi0 : L-1-0=7 := by omega
    have hi1 : L-1-1=6 := by omega
    rw [hi0,h0,h7] at hs0
    rw [hi1,h1,h6] at hs1
    rcases hbad with hbad0 | hbad1
    · exact False.elim (hbad0 hs0)
    · exact False.elim (hbad1 hs1)

private theorem actual_eight_predecessor
    (t L : Nat) (d : Nat → Nat) (p : List Nat)
    (hL : 9≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 8=p) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ 8≤K ∧
      wordPrefix (columnSum e K) 8 ∈ prefixPredecessors p := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hmap⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : nextWidth q K≤K+1 := by unfold nextWidth; split <;> omega
  have hK : 8≤K := by omega
  have hcols : wordPrefix (nextColumns q K) 8=wordPrefix (columnSum d L) 8 := by
    change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,nextColumns q K 3,nextColumns q K 4,nextColumns q K 5,nextColumns q K 6,nextColumns q K 7]=
      [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4,columnSum d L 5,columnSum d L 6,columnSum d L 7]
    rw [hmap 0 (by omega),hmap 1 (by omega),hmap 2 (by omega),hmap 3 (by omega),hmap 4 (by omega),hmap 5 (by omega),hmap 6 (by omega),hmap 7 (by omega)]
  have hmem := actual_mem_prefixPredecessors q K 8 ha (by decide) hK
  rw [hcols,hp] at hmem
  exact ⟨e,K,he,hK,hmem⟩

theorem eight_ancestor_dead_actual_impossible {p : List Nat} (hdead : EightAncestorDead p) :
    ∀ (t L : Nat) (d : Nat → Nat), 8≤L →
      Canonical (orbit 196 t) d L →
      wordPrefix (columnSum d L) 8=p → False := by
  induction hdead with
  | @step p hbad _hprevious ih =>
    intro t L d hL hd hp
    have hL9 := actual_eight_nonreflection_width t L d p hL hd hp hbad
    obtain ⟨e,K,he,hK,hmem⟩ := actual_eight_predecessor t L d p hL9 hd hp
    exact ih (wordPrefix (columnSum e K) 8) hmem (t-1) K e hK he rfl

theorem excluded_eighth_roots_actual_impossible
    (p : List Nat) (hbad : p ∈ excludedEighthRoots)
    (t L : Nat) (d : Nat → Nat) (hL : 8≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 8=p) : False :=
  eight_ancestor_dead_actual_impossible (excluded_eighth_roots_dead p hbad) t L d hL hd hp

theorem actual_pone_eighth_correlations
    (t L a b w beta e : Nat) (d : Nat → Nat)
    (hL : 8≤L) (ha : a<2) (hb : b<2) (hw : w<2)
    (hbeta : beta<2) (he : e<2) (hbetaw : beta≤w) (hab : 1≤a+b)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 8=
      [18,11,12,8+9*a,8+9*b,0,9+9*w,9*beta+e]) :
    (a=0 → w=0 ∧ e=1) ∧ (a=1 ∧ b=0 ∧ w=1 → beta=1) := by
  apply Classical.byContradiction
  intro hcorr
  have haCases : a=0 ∨ a=1 := by omega
  have hbCases : b=0 ∨ b=1 := by omega
  have hwCases : w=0 ∨ w=1 := by omega
  have hbetaCases : beta=0 ∨ beta=1 := by omega
  have heCases : e=0 ∨ e=1 := by omega
  have hbad : [18,11,12,8+9*a,8+9*b,0,9+9*w,9*beta+e] ∈ excludedEighthRoots := by
    rcases haCases with rfl | rfl <;>
      rcases hbCases with rfl | rfl <;>
      rcases hwCases with rfl | rfl <;>
      rcases hbetaCases with rfl | rfl <;>
      rcases heCases with rfl | rfl <;>
      simp_all [excludedEighthRoots]
  exact excluded_eighth_roots_actual_impossible _ hbad t L d hL hd hp

#print axioms excluded_eighth_roots_dead
#print axioms eight_ancestor_dead_actual_impossible
#print axioms excluded_eighth_roots_actual_impossible
#print axioms actual_pone_eighth_correlations

end Actual196SourceNineE8ConstrainedEighthExclusions
