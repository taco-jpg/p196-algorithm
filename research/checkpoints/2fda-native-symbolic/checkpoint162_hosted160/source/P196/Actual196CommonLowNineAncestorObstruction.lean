import Lean
import P196.Actual196OneEightNineTwelveObstruction
import P196.Actual196HighFourthEighteenNongrowingCut
import P196.Actual196CommonLowNinePredecessorObstruction

/-! The common actual low-nine ancestor is excluded through its identical
growing predecessor and the exact nongrowing predecessor of that row.
Existing actual predecessor and balance interfaces retain their attribution. -/
namespace Actual196CommonLowNineAncestorObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196CommonLowNinePredecessorObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "commonNinePrior%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196OneEightNineTwelveObstruction
    (`Actual196OneEightNineTwelveObstruction ++ n.getId)))

private theorem ten_bit_eleven_bit_sixteen_growing_false
    (a c : Nat) (_ha : a<2) (hc : c<2) (s : List Nat)
    (h : OverflowTail [7+9*a,11,7+9*c,16] s 9 0 1) : False := by
  obtain ⟨A,u,s1,_hs0,hA,hu,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,v,s2,_hs1,hB,hv,hy1,he1,tail1⟩ := overflow_uncons tail0
  obtain ⟨C,w,s3,_hs2,hC,hw,hy2,he2,tail2⟩ := overflow_uncons tail1
  obtain ⟨D,z,_s4,_hs3,_hD,hz,hy3,he3,_tail3⟩ := overflow_uncons tail2
  have hu1 : u=1 := by
    simp only [SevenColumn.carry] at hy0
    omega
  rw [hu1] at he0 hy1
  have hA17 : A=17 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 he0
    have hm : A%10<10 := Nat.mod_lt _ (by decide)
    omega
  have hAlow : SevenColumn.carry A 0=1 := by rw [hA17]; decide
  rw [hAlow,hA17] at he1
  rw [hA17] at hy1
  obtain ⟨hBeq,hBlow⟩ := growing_source_balance 8 3 1 B v w
    (by decide) (by decide) (by decide) hB hv hw hy1 he1 hy2
  have hBn : SevenColumn.carry B (SevenColumn.carry A 0)=v := by
    rw [hAlow]
    exact hBlow
  rw [hBn,hBeq] at he2
  rw [hBeq] at hy2
  have hbound := growing_output_bounds 3 v (7+9*c) C w hv hw hy2 he2
  have hc0 : c=0 := by omega
  rw [hc0] at he2
  change 3+4=SevenColumn.lowDigit C v+SevenColumn.lowDigit (3+9*v) w at he2
  obtain ⟨hCeq,hClow⟩ := growing_source_balance 3 4 v C w z
    (by decide) (by decide) hv hC hw hz hy2 he2 hy3
  have hCn : SevenColumn.carry C
      (SevenColumn.carry B (SevenColumn.carry A 0))=w := by
    rw [hBn]
    exact hClow
  rw [hCn,hCeq] at he3
  rw [hCeq] at hy3
  have hlast := growing_output_bounds 4 w 16 D z hw hz hy3 he3
  omega

private theorem ten_bit_eleven_bit_nongrowing_sources
    (a c : Nat) (ha : a<2) (hc : c<2) (s : List Nat)
    (h : NoOverflow [10,7+9*a,11,7+9*c] s 0 0) :
    (∃ U, s=[5,3,15,U]) ∨ (∃ U, 13≤U ∧ s=[5,8,5,U]) := by
  obtain ⟨A,u,s1,hs0,hA,hu,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=5 ∧ u=0 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 10 A 0 0 u
      (by decide) (by decide) (by decide) hA (by decide) hu hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,v,s2,hs1,hB,hv,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have hab : a=0 ∨ a=1 := by omega
  rcases hab with rfl | rfl
  · have h1 : B=3 ∧ v=1 ∧ SevenColumn.carry B 0=0 := by
      simpa using nongrowing_inverse_unique 7 B 0 0 v
        (by decide) (by decide) (by decide) hB (by decide) hv hy1 he1
    rw [h1.2.2,h1.2.1] at tail1
    obtain ⟨C,w,s3,hs2,hC,hw,hy2,he2,tail2⟩ := nongrowing_uncons tail1
    have h2 : C=15 ∧ w=1 ∧ SevenColumn.carry C 0=1 := by
      simpa using nongrowing_inverse_unique 11 C 0 1 w
        (by decide) (by decide) (by decide) hC (by decide) hw hy2 he2
    obtain ⟨D,_z,s4,hs3,_hD,_hz,_hy3,_he3,tail3⟩ := nongrowing_uncons tail2
    have hs4 : s4=[] := by cases tail3 <;> rfl
    left
    refine ⟨D,?_⟩
    rw [hs0,hs1,hs2,hs3,hs4,h0.1,h1.1,h2.1]
  · have h1 : B=8 ∧ v=0 ∧ SevenColumn.carry B 0=0 := by
      simpa using nongrowing_inverse_unique 16 B 0 0 v
        (by decide) (by decide) (by decide) hB (by decide) hv hy1 he1
    rw [h1.2.2,h1.2.1] at tail1
    obtain ⟨C,w,s3,hs2,hC,hw,hy2,he2,tail2⟩ := nongrowing_uncons tail1
    have h2 : C=5 ∧ w=1 ∧ SevenColumn.carry C 0=0 := by
      simpa using nongrowing_inverse_unique 11 C 0 0 w
        (by decide) (by decide) (by decide) hC (by decide) hw hy2 he2
    rw [h2.2.2,h2.2.1] at tail2
    obtain ⟨D,z,s4,hs3,hD,hz,hy3,he3,tail3⟩ := nongrowing_uncons tail2
    have hs4 : s4=[] := by cases tail3 <;> rfl
    have hD13 : 13≤D := by
      simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy3 he3
      have hcb : c=0 ∨ c=1 := by omega
      rcases hcb with rfl | rfl <;> omega
    right
    refine ⟨D,hD13,?_⟩
    rw [hs0,hs1,hs2,hs3,hs4,h0.1,h1.1,h2.1]

theorem actual_ten_bit_eleven_bit_sixteen_impossible
    (t L a c : Nat) (d : Nat → Nat)
    (hL : 6≤L) (ha : a<2) (hc : c<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[10,7+9*a,11,7+9*c,16,9]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hmap⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have hq : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : L≤K+1 := by
    rw [← hw]
    unfold nextWidth
    split <;> omega
  have hK5 : 5≤K := by omega
  have hip := ((upperThirdPrior% image_six) q K L d hL hmap).trans hp
  have h0o : nextColumns q K 0=10 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hip
  have h1o : nextColumns q K 1=7+9*a :=
    congrArg (fun xs : List Nat => xs.getD 1 0) hip
  have h2o : nextColumns q K 2=11 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) hip
  have h3o : nextColumns q K 3=7+9*c :=
    congrArg (fun xs : List Nat => xs.getD 3 0) hip
  have h4o : nextColumns q K 4=16 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) hip
  have hmode : DecimalDigits.carry q K=0 := by
    by_cases hn : DecimalDigits.carry q K=0
    · exact hn
    ·
      have hb := DecimalDigits.carry_bounded q K hq.2.2.1 K (Nat.le_refl K)
      have ho1 : DecimalDigits.carry q K=1 := by omega
      have hem := folded_emission_overflow q K 0 hq.1 ho1
      have hout : nextColumns q K 0=1+SevenColumn.lowDigit (q 0) 0 := by
        simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho1,
          DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hem
      have hq0 : q 0<19 := by
        have hh := hq.2.2.1 0 hq.1
        omega
      have hq9 : q 0=9 := by
        simp only [SevenColumn.lowDigit] at hout
        omega
      have htail := actual_overflowTail q K 1 4 hq (by decide) hK5 ho1
      have hidx : K-1+1=K := by omega
      rw [Nat.sub_self,hidx,ho1] at htail
      change OverflowTail (segment (nextColumns q K) 1 4) (segment q 1 4)
        (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
      have hrest : segment (nextColumns q K) 1 4=[7+9*a,11,7+9*c,16] := by
        change [nextColumns q K 1,nextColumns q K 2,
          nextColumns q K 3,nextColumns q K 4]=_
        rw [h1o,h2o,h3o,h4o]
      rw [hrest,hq9] at htail
      change OverflowTail [7+9*a,11,7+9*c,16] (segment q 1 4) 9 0 1 at htail
      exact False.elim (ten_bit_eleven_bit_sixteen_growing_false a c ha hc _ htail)
  have hKL : K=L := by simpa [nextWidth,hmode] using hw
  have hip4 : wordPrefix (nextColumns q K) 4=[10,7+9*a,11,7+9*c] := by
    rw [prefix_four,h0o,h1o,h2o,h3o]
  have hno := nongrowing_prefix q K 4 [10,7+9*a,11,7+9*c] hq
    (by omega) hmode hip4
  rcases ten_bit_eleven_bit_nongrowing_sources a c ha hc _ hno with
    ⟨U,hpU⟩ | ⟨U,hU,hpU⟩
  · exact actual_five_three_fifteen_impossible (t-1) K U e (by omega) he hpU
  · exact actual_five_eight_five_high_impossible (t-1) K U e (by omega) hU he hpU

private theorem one_eight_nine_nine_fourteen_six_growing_source
    (s : List Nat) (h : OverflowTail [8,9,9,14,6] s 10 1 1) :
    ∃ a b c, a<2 ∧ b<2 ∧ c<2 ∧
      s=[7+9*a,2+9*b,7+9*c,16,9] := by
  obtain ⟨A,u,s1,hs0,hA,hu,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,v,s2,hs1,hB,hv,hy1,he1,tail1⟩ := overflow_uncons tail0
  obtain ⟨C,w,s3,hs2,hC,hw,hy2,he2,tail2⟩ := overflow_uncons tail1
  obtain ⟨D,z,s4,hs3,hD,hz,hy3,he3,tail3⟩ := overflow_uncons tail2
  obtain ⟨E,r,s5,hs4,hE,hr,hy4,he4,tail4⟩ := overflow_uncons tail3
  obtain ⟨n,hn,hy5⟩ := tail4.outer_carry
  obtain ⟨hAeq,hAlow⟩ := growing_source_balance 1 7 1 A u v
    (by decide) (by decide) (by decide) hA hu hv hy0 he0 hy1
  rw [hAeq] at hy1
  rw [hAlow,hAeq] at he1
  obtain ⟨hBeq,hBlow⟩ := growing_source_balance 7 2 u B v w
    (by decide) (by decide) hu hB hv hw hy1 he1 hy2
  have hBn : SevenColumn.carry B (SevenColumn.carry A 1)=v := by
    rw [hAlow]
    exact hBlow
  rw [hBeq] at hy2
  rw [hBn,hBeq] at he2
  obtain ⟨hCeq,hClow⟩ := growing_source_balance 2 7 v C w z
    (by decide) (by decide) hv hC hw hz hy2 he2 hy3
  have hCn : SevenColumn.carry C
      (SevenColumn.carry B (SevenColumn.carry A 1))=w := by
    rw [hBn]
    exact hClow
  rw [hCeq] at hy3
  rw [hCn,hCeq] at he3
  obtain ⟨hDeq,hDlow⟩ := growing_source_balance 7 7 w D z r
    (by decide) (by decide) hw hD hz hr hy3 he3 hy4
  have hDn : SevenColumn.carry D
      (SevenColumn.carry C
        (SevenColumn.carry B (SevenColumn.carry A 1)))=z := by
    rw [hCn]
    exact hDlow
  rw [hDeq] at hy4
  rw [hDn,hDeq] at he4
  have hz1 : z=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy4 he4
    omega
  have hD16 : D=16 := by omega
  have hE9 : E=9 := by
    rw [hz1] at hy4 he4
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy4 he4 hy5
    omega
  have hs5 : s5=[] := by cases tail4 <;> rfl
  refine ⟨u,v,w,hu,hv,hw,?_⟩
  rw [hs0,hs1,hs2,hs3,hs4,hs5,hAeq,hBeq,hCeq,hD16,hE9]

theorem actual_one_eight_nine_nine_fourteen_six_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[1,8,9,9,14,6]) : False := by
  have hhead : columnSum d L 0=1 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have hlast : columnSum d L 5=6 :=
    congrArg (fun xs : List Nat => xs.getD 5 0) hp
  have hL7 : 7≤L := by
    by_cases hh : 7≤L
    · exact hh
    · have hs := columnSum_symmetric d L 0 (by omega)
      rw [show L-1-0=5 by omega] at hs
      omega
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hmap,ho⟩ :=
    actual_head_one_growing_predecessor t L d ht (by omega) hd hhead
  let q := columnSum e K
  have hq : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  change DecimalDigits.carry q K=1 at ho
  have hKL : K+1=L := by simpa [nextWidth,ho] using hw
  have hK6 : 6≤K := by omega
  have hip := ((upperThirdPrior% image_six) q K L d hL hmap).trans hp
  have h0o : nextColumns q K 0=1 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hip
  have h1o : nextColumns q K 1=8 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) hip
  have h2o : nextColumns q K 2=9 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) hip
  have h3o : nextColumns q K 3=9 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) hip
  have hip4 : wordPrefix (nextColumns q K) 4=[1,8,9,9] := by
    rw [prefix_four,h0o,h1o,h2o,h3o]
  have hf := growing_four_frame 1 8 9 9 (by decide) (by decide)
    q K hq (by omega) ho hip4
  have htail := actual_overflowTail q K 1 5 hq (by decide) hK6 ho
  have hidx : K-1+1=K := by omega
  rw [Nat.sub_self,hidx,ho] at htail
  change OverflowTail (segment (nextColumns q K) 1 5) (segment q 1 5)
    (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have hrest := congrArg List.tail hip
  change segment (nextColumns q K) 1 5=[8,9,9,14,6] at hrest
  rw [hrest,hf.1] at htail
  change OverflowTail [8,9,9,14,6] (segment q 1 5) 10 1 1 at htail
  obtain ⟨a,b,c,ha,hb,hc,hs⟩ := one_eight_nine_nine_fourteen_six_growing_source _ htail
  have hq1 : q 1=7+9*a := congrArg (fun xs : List Nat => xs.getD 0 0) hs
  have hq2 : q 2=2+9*b := congrArg (fun xs : List Nat => xs.getD 1 0) hs
  have hq3 : q 3=7+9*c := congrArg (fun xs : List Nat => xs.getD 2 0) hs
  have hq4 : q 4=16 := congrArg (fun xs : List Nat => xs.getD 3 0) hs
  have hq5 : q 5=9 := congrArg (fun xs : List Nat => xs.getD 4 0) hs
  have hb1 : b=1 := by
    by_cases hn : b=1
    · exact hn
    ·
      have hb0 : b=0 := by omega
      have hpq : wordPrefix q 4=[10,7+9*a,2,7+9*c] := by
        rw [prefix_four,hf.1,hq1,hq2,hq3,hb0]
      exact False.elim ((commonNinePrior% actual_ten_bit_second_two_impossible)
        (t-1) K a (7+9*c) e hK6 ha he hpq)
  have hpq : wordPrefix q 6=[10,7+9*a,11,7+9*c,16,9] := by
    change [q 0,q 1,q 2,q 3,q 4,q 5]=_
    rw [hf.1,hq1,hq2,hq3,hq4,hq5,hb1]
  exact actual_ten_bit_eleven_bit_sixteen_impossible (t-1) K a c e hK6 ha hc he hpq

end Actual196CommonLowNineAncestorObstruction

#print axioms Actual196CommonLowNineAncestorObstruction.actual_ten_bit_eleven_bit_sixteen_impossible
#print axioms Actual196CommonLowNineAncestorObstruction.actual_one_eight_nine_nine_fourteen_six_impossible
