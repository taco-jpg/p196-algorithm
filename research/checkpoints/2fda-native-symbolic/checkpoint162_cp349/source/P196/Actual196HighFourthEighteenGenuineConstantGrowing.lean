import P196.Actual196HighFourthEighteenGenuineConstantArm

namespace Actual196HighFourthEighteenGenuineConstantGrowing

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196FourteenSourceNineReturnSlice
  (growing_actual_interior_balance first_three_of_four FiveTwelveGrowingPorts)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196TwoFourteenOuterAncestry
open Actual196HighFourthEighteenGenuineConstantArm

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem five_seven_nine_eleven_width
    (L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hp : wordPrefix (columnSum d L) 4=[5,7,9,11]) : 8≤L := by
  have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have h2 := congrArg (fun xs : List Nat => xs.getD 2 0) hp
  have h3 := congrArg (fun xs : List Nat => xs.getD 3 0) hp
  change columnSum d L 1=7 at h1
  change columnSum d L 2=9 at h2
  change columnSum d L 3=11 at h3
  by_cases hwide : 8≤L
  · exact hwide
  · apply False.elim
    have hc : L=5 ∨ L=6 ∨ L=7 := by omega
    rcases hc with rfl|rfl|rfl
    · have hs := DecimalDigits.columnSum_symmetric d 5 1 (by decide)
      change columnSum d 5 1=columnSum d 5 3 at hs
      omega
    · have hs := DecimalDigits.columnSum_symmetric d 6 2 (by decide)
      change columnSum d 6 2=columnSum d 6 3 at hs
      omega
    · have hc := FoldedDecimal.odd_center_input d 3
      change columnSum d 7 3=2*d 3 at hc
      omega

private theorem actual_five_seven_nine_eleven_growing_predecessor
    (t L : Nat) (d : Nat → Nat) (hL : 8 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [5,7,9,11]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K+1 = L ∧ 7 ≤ K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have hadm : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 7 ≤ K := by omega
  have hshort := first_three_of_four (columnSum d L) 5 7 9 11 hp
  have hip := (image_three q K L d (by omega) hcols).trans hshort
  have ho : DecimalDigits.carry q K = 1 := by
    by_cases hz : DecimalDigits.carry q K = 0
    · have hno := nongrowing_prefix q K 3 [5,7,9] hadm (by omega) hz hip
      have hsource := five_seven_nine_nongrowing_source _ hno
      exact False.elim (actual_two_thirteen_even_large_impossible (t-1) K 0 e
        (by omega) (by decide) he hsource)
    · have hb := DecimalDigits.carry_bounded q K hadm.2.2.1 K (Nat.le_refl K)
      omega
  have hKL : K+1 = L := by simpa [nextWidth,ho] using hwidth
  exact ⟨e,K,he,hKL,hK,hwidth,hcols,ho⟩

private theorem five_seven_nine_eleven_growing_source
    (q : Nat → Nat) (K : Nat) (hadm : Admissible K q) (hK : 4 ≤ K)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 4 = [5,7,9,11]) :
    ∃ p z r n, FiveTwelveGrowingPorts q K p z r n ∧
      DecimalDigits.carry q 4 = r ∧
      wordPrefix q 4 = [14,2+9*p,7+9*z,4+9*r] := by
  obtain ⟨h0,_tail⟩ := growing_four_frame 5 7 9 11
    (by decide) (by decide) q K hadm hK ho hp
  change q 0 = 14 at h0
  have hc1 : DecimalDigits.carry q 1 = 1 := by
    change (q 0+0)/10 = 1
    rw [h0]
  let p := DecimalDigits.carry q (K-1)
  let z := DecimalDigits.carry q (K-2)
  let r := DecimalDigits.carry q (K-3)
  let n := DecimalDigits.carry q (K-4)
  have hpbit : p < 2 := by
    have hb := DecimalDigits.carry_bounded q K hadm.2.2.1 (K-1) (by omega)
    dsimp [p]
    omega
  have hzbit : z < 2 := by
    have hb := DecimalDigits.carry_bounded q K hadm.2.2.1 (K-2) (by omega)
    dsimp [z]
    omega
  have hrbit : r < 2 := by
    have hb := DecimalDigits.carry_bounded q K hadm.2.2.1 (K-3) (by omega)
    dsimp [r]
    omega
  have hnbit : n < 2 := by
    have hb := DecimalDigits.carry_bounded q K hadm.2.2.1 (K-4) (by omega)
    dsimp [n]
    omega
  have he1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have he2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  have he3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change nextColumns q K 1 = 7 at he1
  change nextColumns q K 2 = 9 at he2
  change nextColumns q K 3 = 11 at he3
  have hi1 : K-1+1 = K := by omega
  have hupper1 : DecimalDigits.carry q (K-1+1) = 1 := by
    rw [hi1]
    exact ho
  obtain ⟨h1,hc2⟩ := growing_actual_interior_balance q K 1 5 2 1 hadm
    (by decide) (by omega) ho (by decide) (by decide) (by decide)
    (by simpa using h0) hc1 hupper1 he1
  change q 1 = 2+9*p at h1
  change DecimalDigits.carry q 2 = p at hc2
  have hi2 : K-2+1 = K-1 := by omega
  have hupper2 : DecimalDigits.carry q (K-2+1) = p := by
    rw [hi2]
  obtain ⟨h2,hc3⟩ := growing_actual_interior_balance q K 2 2 7 p hadm
    (by decide) (by omega) ho (by decide) (by decide) hpbit
    h1 hc2 hupper2 he2
  change q 2 = 7+9*z at h2
  change DecimalDigits.carry q 3 = z at hc3
  have hi3 : K-3+1 = K-2 := by omega
  have hupper3 : DecimalDigits.carry q (K-3+1) = z := by
    rw [hi3]
  obtain ⟨h3,hc4⟩ := growing_actual_interior_balance q K 3 7 4 z hadm
    (by decide) (by omega) ho (by decide) (by decide) hzbit
    h2 hc3 hupper3 he3
  change q 3 = 4+9*r at h3
  change DecimalDigits.carry q 4 = r at hc4
  have hi23 : K-1-2 = K-3 := by omega
  have hi34 : K-1-3 = K-4 := by omega
  have hreverse2 := (folded_carry_transition q K 2 (by omega) hadm.2.2.2.1).2
  rw [hi23] at hreverse2
  have hport2 : SevenColumn.carry (q 2) r = z := hreverse2.symm
  have hreverse3 := (folded_carry_transition q K 3 (by omega) hadm.2.2.2.1).2
  rw [hi34] at hreverse3
  have hterminal : SevenColumn.carry (q 3) n = r := hreverse3.symm
  have hports : FiveTwelveGrowingPorts q K p z r n :=
    ⟨hpbit,hzbit,hrbit,hnbit,rfl,rfl,rfl,rfl,hc1,hc2,hc3,hport2,hterminal⟩
  have hsource : wordPrefix q 4 = [14,2+9*p,7+9*z,4+9*r] := by
    rw [prefix_four,h0,h1,h2,h3]
  exact ⟨p,z,r,n,hports,hc4,hsource⟩

theorem actual_five_seven_nine_eleven_growing_history
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[5,7,9,11]) :
    8≤L ∧ ∃ (e : Nat → Nat) (K : Nat),
      Canonical (orbit 196 (t-1)) e K ∧ K+1=L ∧ 7≤K ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ j, j<L → nextColumns (columnSum e K) K j=columnSum d L j) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      ∃ p z r n, FiveTwelveGrowingPorts (columnSum e K) K p z r n ∧
        DecimalDigits.carry (columnSum e K) 4=r ∧
        wordPrefix (columnSum e K) 4=[14,2+9*p,7+9*z,4+9*r] ∧
        (K=7 → r=0 ∧ n=z) := by
  have hwidth := five_seven_nine_eleven_width L d hL hp
  obtain ⟨e,K,he,hKL,hK,hw,hm,hg⟩ :=
    actual_five_seven_nine_eleven_growing_predecessor t L d hwidth hd hp
  have ha := canonical_admissible _ _ _ he
  have hip := (image_four (columnSum e K) K L d (by omega) hm).trans hp
  obtain ⟨p,z,r,n,hports,hc4,hs⟩ :=
    five_seven_nine_eleven_growing_source (columnSum e K) K ha (by omega) hg hip
  have hseven : K=7 → r=0 ∧ n=z := by
    intro h7
    have h3 := congrArg (fun xs : List Nat => xs.getD 3 0) hs
    change columnSum e K 3=4+9*r at h3
    have hcenter : columnSum e K 3=2*e 3 := by
      simpa only [h7] using (FoldedDecimal.odd_center_input e 3)
    obtain ⟨_hp,_hz,hr,_hn,_hpeq,_hzeq,_hreq,hneq,_hc1,_hc2,hc3,_hport2,_hterminal⟩ := hports
    have hi : K-4=3 := by omega
    rw [hi,hc3] at hneq
    exact ⟨by omega,hneq⟩
  exact ⟨hwidth,e,K,he,hKL,hK,hw,hm,hg,p,z,r,n,hports,hc4,hs,hseven⟩

theorem actual_two_fourteen_eleven_bit_four_predecessors
    (t L b : Nat) (d : Nat → Nat) (hL : 6≤L) (hb : b<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[2,14,11,5+2*b]) :
    3≤t ∧ ∃ (e f q : Nat → Nat) (K : Nat),
      Canonical (orbit 196 (t-1)) e L ∧
      Canonical (orbit 196 ((t-1)-1)) f K ∧
      Canonical (orbit 196 (((t-1)-1)-1)) q K ∧
      K+1=L ∧ 5≤K ∧
      nextWidth (columnSum e L) L=L ∧
      (∀ j, j<L → nextColumns (columnSum e L) L j=columnSum d L j) ∧
      DecimalDigits.carry (columnSum e L) L=0 ∧
      nextWidth (columnSum f K) K=L ∧
      (∀ j, j<L → nextColumns (columnSum f K) K j=columnSum e L j) ∧
      DecimalDigits.carry (columnSum f K) K=1 ∧
      nextWidth (columnSum q K) K=K ∧
      (∀ j, j<K → nextColumns (columnSum q K) K j=columnSum f K j) ∧
      DecimalDigits.carry (columnSum q K) K=0 ∧
      wordPrefix (columnSum e L) 4=[1,7,5,12+b] ∧
      wordPrefix (columnSum f K) 4=[10,15,9,2+b] ∧
      wordPrefix (columnSum q K) 4=[5,7,9,11] ∧
      4≤t ∧ 8≤K ∧ ∃ (u : Nat → Nat) (U : Nat),
        Canonical (orbit 196 ((((t-1)-1)-1)-1)) u U ∧ U+1=K ∧ 7≤U ∧
        nextWidth (columnSum u U) U=K ∧
        (∀ j, j<K → nextColumns (columnSum u U) U j=columnSum q K j) ∧
        DecimalDigits.carry (columnSum u U) U=1 ∧
        ∃ p z r n, FiveTwelveGrowingPorts (columnSum u U) U p z r n ∧
          DecimalDigits.carry (columnSum u U) 4=r ∧
          wordPrefix (columnSum u U) 4=[14,2+9*p,7+9*z,4+9*r] ∧
          (U=7 → r=0 ∧ n=z) := by
  obtain ⟨ht,e,f,q,K,he,hf,hq,hKL,hK,hwe,hme,hne,hwf,hmf,hgf,
      hwq,hmq,hnq,hep,hfp,hqp⟩ :=
    actual_two_fourteen_eleven_bit_three_predecessors t L b d hL hb hd hp
  obtain ⟨hK8,u,U,hu,hUK,hU,hwu,hmu,hgu,p,z,r,n,hports,hc4,hup,hseven⟩ :=
    actual_five_seven_nine_eleven_growing_history
      (((t-1)-1)-1) K q hK hq hqp
  have hqt := actual_width_four_positive (((t-1)-1)-1) K q (by omega) hq
  exact ⟨ht,e,f,q,K,he,hf,hq,hKL,hK,hwe,hme,hne,hwf,hmf,hgf,
    hwq,hmq,hnq,hep,hfp,hqp,by omega,hK8,u,U,hu,hUK,hU,hwu,hmu,hgu,
    p,z,r,n,hports,hc4,hup,hseven⟩

end Actual196HighFourthEighteenGenuineConstantGrowing

#print axioms Actual196HighFourthEighteenGenuineConstantGrowing.actual_five_seven_nine_eleven_growing_history
#print axioms Actual196HighFourthEighteenGenuineConstantGrowing.actual_two_fourteen_eleven_bit_four_predecessors
