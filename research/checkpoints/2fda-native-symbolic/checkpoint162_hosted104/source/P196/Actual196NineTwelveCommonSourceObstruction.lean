import P196.Actual196NineTwelveCommonSourceCertificate
import P196.Actual196SourceNineE8HighFourthObstruction
import P196.Direct196Overflow.ZeroGapASecondActual

/-!
SOURCE_ONLY_NATIVE_PENDING.
The exact actual common-J source family retains only a=b=1 and c+d<=1.
Every nongrowing predecessor is excluded, so the SAME actual previous
canonical row must grow. No new age, mode or FirstHit premise is assumed.
The generic actual-six exclusion and previous-column construction are
accepted framework reuse with zero additional helper credit.
-/
namespace Actual196NineTwelveCommonSourceObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196SourceNineE8HighFourthObstruction
open Actual196NineTwelveCommonSourceCertificate

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem actual_common_source_bits
    (t L a b c d : Nat) (digits : Nat → Nat)
    (ha : a<2) (hb : b<2) (hc : c<2) (hd : d<2)
    (hL : 6≤L) (hcan : Canonical (orbit 196 t) digits L)
    (hp : wordPrefix (columnSum digits L) 6=
      [9,12,1+9*a,3+9*b,6+9*c,2+9*d]) :
    a=1 ∧ b=1 ∧ c+d≤1 := by
  have hbad : ¬ (a=0 ∨ b=0 ∨ (c=1 ∧ d=1)) := by
    intro h
    exact six_ancestor_dead_actual_impossible
      (common_source_bad_bits_dead a b c d ha hb hc hd h)
      t L digits hL hcan hp
  have ha0 : a≠0 := by
    intro hz
    exact hbad (Or.inl hz)
  have hb0 : b≠0 := by
    intro hz
    exact hbad (Or.inr (Or.inl hz))
  have ha1 : a=1 := by omega
  have hb1 : b=1 := by omega
  have hsum : c+d≤1 := by
    by_cases hsmall : c+d≤1
    · exact hsmall
    · have hc1 : c=1 := by omega
      have hd1 : d=1 := by omega
      exact False.elim (hbad (Or.inr (Or.inr ⟨hc1,hd1⟩)))
  exact ⟨ha1,hb1,hsum⟩

theorem actual_common_source_growing_predecessor
    (t L a b c d : Nat) (digits : Nat → Nat)
    (ha : a<2) (hb : b<2) (hc : c<2) (hd : d<2)
    (hL : 6≤L) (hcan : Canonical (orbit 196 t) digits L)
    (hp : wordPrefix (columnSum digits L) 6=
      [9,12,1+9*a,3+9*b,6+9*c,2+9*d]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ 6≤K ∧ t-1<t ∧
      K+1=L ∧ nextWidth (columnSum e K) K=L ∧
      (∀ j, j<L → nextColumns (columnSum e K) K j=columnSum digits L j) ∧
      DecimalDigits.carry (columnSum e K) K=1 := by
  let r := columnSum digits L
  have har : Admissible L r := canonical_admissible _ _ _ hcan
  have h0 := congrArg (fun z : List Nat => z.getD 0 0) hp
  have h5 := congrArg (fun z : List Nat => z.getD 5 0) hp
  change r 0=9 at h0
  change r 5=2+9*d at h5
  have hL7 : 7≤L := by
    by_cases h7 : 7≤L
    · exact h7
    · apply False.elim
      have h6 : L=6 := by omega
      have hs := har.2.2.2.1 0 (by omega)
      rw [h6] at hs
      change r 0=r 5 at hs
      rw [h0,h5] at hs
      omega
  have ht := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    t L digits (by omega) hcan
  obtain ⟨e,K,he,hw,hmap⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L digits ht hcan
  let q := columnSum e K
  have haq : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  change (∀ j, j<L → nextColumns q K j=r j) at hmap
  have hmax : nextWidth q K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 6≤K := by omega
  have hcols : wordPrefix (nextColumns q K) 6=wordPrefix r 6 := by
    change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,
      nextColumns q K 3,nextColumns q K 4,nextColumns q K 5]=
      [r 0,r 1,r 2,r 3,r 4,r 5]
    rw [hmap 0 (by omega),hmap 1 (by omega),hmap 2 (by omega),
      hmap 3 (by omega),hmap 4 (by omega),hmap 5 (by omega)]
  change wordPrefix r 6=[9,12,1+9*a,3+9*b,6+9*c,2+9*d] at hp
  have hnot : DecimalDigits.carry q K≠0 := by
    intro ho
    have hprefix : wordPrefix (nextColumns q K) 6=
        [9,12,1+9*a,3+9*b,6+9*c,2+9*d] := hcols.trans hp
    have hno := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
      q K 6 [9,12,1+9*a,3+9*b,6+9*c,2+9*d] haq hK ho hprefix
    have hmem := NoOverflow.mem_noOverflowPred hno
    have hdead := common_source_nongrowing_parents_dead
      a b c d ha hb hc hd (wordPrefix q 6) hmem
    exact six_ancestor_dead_actual_impossible hdead (t-1) K e hK he rfl
  have hbound := DecimalDigits.carry_bounded q K haq.2.2.1 K (Nat.le_refl K)
  have hone : DecimalDigits.carry q K=1 := by omega
  have hwidth : K+1=L := by
    simpa only [nextWidth,hone,Nat.one_ne_zero,if_false] using hw
  exact ⟨e,K,he,hK,by omega,hwidth,hw,hmap,hone⟩

#print axioms actual_common_source_bits
#print axioms actual_common_source_growing_predecessor

end Actual196NineTwelveCommonSourceObstruction
