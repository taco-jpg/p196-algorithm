import P196.Agent104P620Witness.ActualPrefix
import P196.Actual196FourteenSourceEighteenZeroReturnStructure
import P196.Direct196Overflow.ZeroGapASecondActual

/-!
An actual four-column obstruction used by the genuine incoming source of
[1,3,6,8,13,17]. Both original third/fourth bits are retained.

The four literal inverse identities below describe three successive forced
nongrowing prefixes and a final prefix with no predecessor. Every displayed
row breaks width-four reflection, so each genuine earlier canonical row still
has at least four columns. No additional age assumption is supplied.

The actual predecessor construction uses the accepted previous_columns and
actual_mem_prefixPredecessors interfaces. It is a width-four specialization
of the existing six-column construction in source f5b28a6d; that framework
has zero independent helper credit here. The sixteen small kernel decisions
are pending first native verification, not an externally evaluated search.
-/
namespace Actual196TenElevenFourThirteenObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem first_predecessors (b c : Nat) (hb : b<2) (hc : c<2) :
    prefixPredecessors [10,11,4+9*b,4+9*c] =
      [[5,5,12+4*b,1+10*b+5*c]] := by
  have hbCases : b=0 ∨ b=1 := by omega
  have hcCases : c=0 ∨ c=1 := by omega
  rcases hbCases with rfl | rfl <;>
    rcases hcCases with rfl | rfl <;> decide +kernel

private theorem second_predecessors (b c : Nat) (hb : b<2) (hc : c<2) :
    prefixPredecessors [5,5,12+4*b,1+10*b+5*c] =
      [[2,12,15+2*b,10+5*b+2*c]] := by
  have hbCases : b=0 ∨ b=1 := by omega
  have hcCases : c=0 ∨ c=1 := by omega
  rcases hbCases with rfl | rfl <;>
    rcases hcCases with rfl | rfl <;> decide +kernel

private theorem third_predecessors (b c : Nat) (hb : b<2) (hc : c<2) :
    prefixPredecessors [2,12,15+2*b,10+5*b+2*c] =
      [[1,6,7+b,15+2*b+c]] := by
  have hbCases : b=0 ∨ b=1 := by omega
  have hcCases : c=0 ∨ c=1 := by omega
  rcases hbCases with rfl | rfl <;>
    rcases hcCases with rfl | rfl <;> decide +kernel

private theorem last_predecessors (b c : Nat) (hb : b<2) (hc : c<2) :
    prefixPredecessors [1,6,7+b,15+2*b+c] = [] := by
  have hbCases : b=0 ∨ b=1 := by omega
  have hcCases : c=0 ∨ c=1 := by omega
  rcases hbCases with rfl | rfl <;>
    rcases hcCases with rfl | rfl <;> decide +kernel

private theorem actual_four_predecessor
    (t L : Nat) (d : Nat → Nat) (p : List Nat)
    (hL : 4≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=p)
    (hsep : p.getD 0 0 ≠ p.getD 3 0) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ 4≤K ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ j, j<L → nextColumns (columnSum e K) K j=columnSum d L j) ∧
      wordPrefix (columnSum e K) 4 ∈ prefixPredecessors p := by
  let r := columnSum d L
  have har : Admissible L r := canonical_admissible _ _ _ hd
  have h0 := congrArg (fun z : List Nat => z.getD 0 0) hp
  have h3 := congrArg (fun z : List Nat => z.getD 3 0) hp
  change r 0=p.getD 0 0 at h0
  change r 3=p.getD 3 0 at h3
  have hL5 : 5≤L := by
    by_cases h5 : 5≤L
    · exact h5
    · exfalso
      have h4 : L=4 := by omega
      have hs := har.2.2.2.1 0 (by omega)
      rw [h4] at hs
      change r 0=r 3 at hs
      rw [h0,h3] at hs
      exact hsep hs
  have ht := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    t L d hL hd
  obtain ⟨e,K,he,hw,hmap⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have haq : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  change (∀ j, j<L → nextColumns q K j=r j) at hmap
  have hmax : nextWidth q K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 4≤K := by omega
  have hcols : wordPrefix (nextColumns q K) 4=wordPrefix r 4 := by
    change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,
      nextColumns q K 3]=[r 0,r 1,r 2,r 3]
    rw [hmap 0 (by omega),hmap 1 (by omega),hmap 2 (by omega),
      hmap 3 (by omega)]
  have hmem := actual_mem_prefixPredecessors q K 4 haq (by decide) hK
  change wordPrefix r 4=p at hp
  rw [hcols,hp] at hmem
  exact ⟨e,K,he,hK,hw,hmap,hmem⟩

theorem actual_ten_eleven_four_thirteen_impossible
    (t L b c : Nat) (d : Nat → Nat)
    (hL : 4≤L) (hb : b<2) (hc : c<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[10,11,4+9*b,4+9*c]) : False := by
  obtain ⟨d1,L1,hd1,hL1,_hw1,_hm1,hp1⟩ :=
    actual_four_predecessor t L d [10,11,4+9*b,4+9*c] hL hd hp
      (by change 10 ≠ 4+9*c; omega)
  rw [first_predecessors b c hb hc] at hp1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp1
  obtain ⟨d2,L2,hd2,hL2,_hw2,_hm2,hp2⟩ :=
    actual_four_predecessor (t-1) L1 d1 [5,5,12+4*b,1+10*b+5*c]
      hL1 hd1 hp1 (by change 5 ≠ 1+10*b+5*c; omega)
  rw [second_predecessors b c hb hc] at hp2
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp2
  obtain ⟨d3,L3,hd3,hL3,_hw3,_hm3,hp3⟩ :=
    actual_four_predecessor (t-1-1) L2 d2 [2,12,15+2*b,10+5*b+2*c]
      hL2 hd2 hp2 (by change 2 ≠ 10+5*b+2*c; omega)
  rw [third_predecessors b c hb hc] at hp3
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp3
  obtain ⟨d4,L4,_hd4,_hL4,_hw4,_hm4,hp4⟩ :=
    actual_four_predecessor (t-1-1-1) L3 d3 [1,6,7+b,15+2*b+c]
      hL3 hd3 hp3 (by change 1 ≠ 15+2*b+c; omega)
  rw [last_predecessors b c hb hc] at hp4
  simp only [List.not_mem_nil] at hp4

theorem actual_ten_two_plus_first_bit_zero
    (t L a b c : Nat) (d : Nat → Nat)
    (hL : 4≤L) (ha : a<2) (hb : b<2) (hc : c<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[10,2+9*a,4+9*b,4+9*c]) :
    a=0 := by
  by_cases hzero : a=0
  · exact hzero
  · have hone : a=1 := by omega
    rw [hone] at hp
    simp only [Nat.reduceMul,Nat.reduceAdd] at hp
    exact False.elim (actual_ten_eleven_four_thirteen_impossible
      t L b c d hL hb hc hd hp)

#print axioms actual_ten_eleven_four_thirteen_impossible
#print axioms actual_ten_two_plus_first_bit_zero

end Actual196TenElevenFourThirteenObstruction
