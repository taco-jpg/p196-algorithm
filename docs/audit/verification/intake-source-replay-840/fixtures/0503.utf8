import P196.C2NineAncestorCertificate
import P196.Actual196FourteenSourceEighteenZeroReturnStructure
import P196.Agent104P620Witness.ActualPrefix

/-!
Width-nine actual soundness, adapted from the accepted width-eight proof
in c54d. Each node checks all four reflected pairs before taking the SAME
canonical predecessor. Both incoming modes and the original source-nine
terminal test are retained through actual_mem_prefixPredecessors.
No extra age or width-ten premise is imposed on the public endpoint.
-/
namespace C2NineAncestorActual

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow SevenColumn
open Actual196FourteenSourceEighteenZeroReturn C2NineAncestorCertificate

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem actual_nine_nonreflection_width
    (t L : Nat) (d : Nat → Nat) (p : List Nat)
    (hL : 9≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 9=p)
    (hbad : BreaksNineReflection p) : 10≤L := by
  by_cases hlarge : 10≤L
  · exact hlarge
  · have hLeq : L=9 := by omega
    have ha := canonical_admissible _ _ _ hd
    have hs0 := ha.2.2.2.1 0 (by omega)
    have hs1 := ha.2.2.2.1 1 (by omega)
    have hs2 := ha.2.2.2.1 2 (by omega)
    have hs3 := ha.2.2.2.1 3 (by omega)
    have h0 := congrArg (fun s : List Nat => s.getD 0 0) hp
    have h1 := congrArg (fun s : List Nat => s.getD 1 0) hp
    have h2 := congrArg (fun s : List Nat => s.getD 2 0) hp
    have h3 := congrArg (fun s : List Nat => s.getD 3 0) hp
    have h5 := congrArg (fun s : List Nat => s.getD 5 0) hp
    have h6 := congrArg (fun s : List Nat => s.getD 6 0) hp
    have h7 := congrArg (fun s : List Nat => s.getD 7 0) hp
    have h8 := congrArg (fun s : List Nat => s.getD 8 0) hp
    change columnSum d L 0=p.getD 0 0 at h0
    change columnSum d L 1=p.getD 1 0 at h1
    change columnSum d L 2=p.getD 2 0 at h2
    change columnSum d L 3=p.getD 3 0 at h3
    change columnSum d L 5=p.getD 5 0 at h5
    change columnSum d L 6=p.getD 6 0 at h6
    change columnSum d L 7=p.getD 7 0 at h7
    change columnSum d L 8=p.getD 8 0 at h8
    have hi0 : L-1-0=8 := by omega
    have hi1 : L-1-1=7 := by omega
    have hi2 : L-1-2=6 := by omega
    have hi3 : L-1-3=5 := by omega
    rw [hi0,h0,h8] at hs0
    rw [hi1,h1,h7] at hs1
    rw [hi2,h2,h6] at hs2
    rw [hi3,h3,h5] at hs3
    rcases hbad with hb0 | hb1 | hb2 | hb3
    · exact False.elim (hb0 hs0)
    · exact False.elim (hb1 hs1)
    · exact False.elim (hb2 hs2)
    · exact False.elim (hb3 hs3)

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

#print axioms nine_ancestor_dead_actual_impossible
end C2NineAncestorActual
