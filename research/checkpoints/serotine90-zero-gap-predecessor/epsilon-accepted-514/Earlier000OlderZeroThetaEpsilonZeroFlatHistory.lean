import Lean
import P196.Direct196Nongrowth.Earlier000OlderZeroThetaEpsilonZeroActual
namespace P196.Direct196Nongrowth.Earlier000OlderZeroThetaEpsilonZeroFlatHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection OverflowCarryNormalization
open SevenColumn (NoOverflow)
open Actual196FourteenSourceNineReturnSlice (nongrowing_uncons nongrowing_prefix prefix_four)
open P196.Direct196Nongrowth.Earlier000OlderSixNineZeroThetaGrowing
open P196.Direct196Nongrowth.Earlier000OlderZeroThetaEpsilonZeroActual
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000
open Lean in
macro "acceptedFifteenZeroFlatRelation" : term =>
  pure (mkIdent (mkPrivateNameCore `P196.Actual196FourteenSourceEighteenOneGrowing
    `Actual196FourteenSourceEighteenOneGrowing.actual_fifteen_nongrowing_relation))

theorem epsilon_zero_unequal_bits_local_witness :
    NoOverflow [15,3,0,1,18] [7,11,9,10,8] 0 0 := by
  apply NoOverflow.cons (z := 1) (by decide) (by decide) (by decide) (by decide)
  apply NoOverflow.cons (z := 1) (by decide) (by decide) (by decide) (by decide)
  apply NoOverflow.cons (z := 1) (by decide) (by decide) (by decide) (by decide)
  apply NoOverflow.cons (z := 0) (by decide) (by decide) (by decide) (by decide)
  apply NoOverflow.cons (z := 1) (by decide) (by decide) (by decide) (by decide)
  exact NoOverflow.nil _ _

theorem epsilon_zero_equal_bits_not_forced :
    ¬ (∀ (c d : Nat) (s : List Nat), c < 2 → d < 2 → c ≤ d →
      NoOverflow [15,3,0,1+9*c,9+9*d] s 0 0 → c = d) := by
  intro h
  have hbad := h 0 1 [7,11,9,10,8] (by decide) (by decide) (by decide)
    epsilon_zero_unequal_bits_local_witness
  omega

theorem nongrowing_fifteen_three_zero_fifth_cases
    (c d : Nat) (s : List Nat) (hc : c < 2) (hd : d < 2) (hcd : c ≤ d)
    (h : NoOverflow [15,3,0,1+9*c,9+9*d] s 0 0) :
    ((c = 0 ∧ d = 0 ∧ (s = [7,11,9,10,4] ∨ s = [7,11,9,10,9])) ∨
     (c = 0 ∧ d = 1 ∧ s = [7,11,9,10,8]) ∨
     (c = 1 ∧ d = 1 ∧ s = [7,11,9,14,18])) := by
  obtain ⟨A,p,s1,hs0,hA,hp,hy0,hv0,tail0⟩ := nongrowing_uncons h
  have hfirst : A = 7 ∧ p = 1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0
    omega
  obtain ⟨rfl,rfl⟩ := hfirst
  obtain ⟨B,q,s2,hs1,hB,hq,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  have hsecond : B = 11 ∧ q = 1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
    omega
  obtain ⟨rfl,rfl⟩ := hsecond
  obtain ⟨C,r,s3,hs2,hC,hr,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  have hthird : C = 9 ∧ r = 1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    omega
  obtain ⟨rfl,rfl⟩ := hthird
  obtain ⟨D,z,s4,hs3,hD,hz,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨E,n,s5,hs4,hE,hn,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
  cases tail4
  rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
  · have hfourth : D = 10 ∧ z = 0 := by
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
      omega
    obtain ⟨rfl,rfl⟩ := hfourth
    rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl
    · have hfifth : E = 4 ∨ E = 9 := by
        simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy4 hv4
        omega
      refine Or.inl ⟨rfl,rfl,?_⟩
      rcases hfifth with rfl | rfl
      · exact Or.inl (by rw [hs0,hs1,hs2,hs3,hs4])
      · exact Or.inr (by rw [hs0,hs1,hs2,hs3,hs4])
    · have hfifth : E = 8 := by
        simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy4 hv4
        omega
      subst E
      exact Or.inr (Or.inl ⟨rfl,rfl,by rw [hs0,hs1,hs2,hs3,hs4]⟩)
  · have hd1 : d = 1 := by omega
    subst hd1
    have hfourth : D = 14 ∧ z = 1 := by
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
      omega
    obtain ⟨rfl,rfl⟩ := hfourth
    have hfifth : E = 18 := by
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy4 hv4
      omega
    subst E
    exact Or.inr (Or.inr ⟨rfl,rfl,by rw [hs0,hs1,hs2,hs3,hs4]⟩)

theorem actual_zero_theta_epsilon_zero_flat_history
    (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hPorts : SixNineZeroThetaGrowingPorts (columnSum d L) L 0) :
    (SixNineZeroThetaGrowingPorts (columnSum d L) L 0 ∧
      DecimalDigits.carry (columnSum d L) (L-1) = 0 ∧
      DecimalDigits.carry (columnSum d L) (L-2) = 0 ∧
      DecimalDigits.carry (columnSum d L) 2 = 0 ∧
      DecimalDigits.carry (columnSum d L) 3 = 0 ∧
      wordPrefix (columnSum d L) 3 = [15,3,0]) ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      NoOverflow [15,3,0,1+9*DecimalDigits.carry (columnSum d L) (L-3),
        9+9*DecimalDigits.carry (columnSum d L) (L-4)]
        (wordPrefix (columnSum e K) 5) 0 0 ∧
      ((DecimalDigits.carry (columnSum d L) (L-3) = 0 ∧
        DecimalDigits.carry (columnSum d L) (L-4) = 0 ∧
        (wordPrefix (columnSum e K) 5 = [7,11,9,10,4] ∨
         wordPrefix (columnSum e K) 5 = [7,11,9,10,9])) ∨
       (DecimalDigits.carry (columnSum d L) (L-3) = 0 ∧
        DecimalDigits.carry (columnSum d L) (L-4) = 1 ∧
         wordPrefix (columnSum e K) 5 = [7,11,9,10,8]) ∨
       (DecimalDigits.carry (columnSum d L) (L-3) = 1 ∧
        DecimalDigits.carry (columnSum d L) (L-4) = 1 ∧
         wordPrefix (columnSum e K) 5 = [7,11,9,14,18])) := by
  have hOld := actual_zero_theta_epsilon_zero_leading_zero_bits t L d hL hd hPorts
  let q := columnSum d L
  have hq : Admissible L q := canonical_admissible _ _ _ hd
  have hp3 := hOld.2.2.2.2.2
  have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) hp3
  have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) hp3
  have h2 := congrArg (fun xs : List Nat => xs.getD 2 0) hp3
  change q 0 = 15 at h0
  change q 1 = 3 at h1
  change q 2 = 0 at h2
  have hTail : q 3 = 1+9*DecimalDigits.carry q (L-3) ∧
      q 4 = 9+9*DecimalDigits.carry q (L-4) ∧
      DecimalDigits.carry q (L-3) ≤ DecimalDigits.carry q (L-4) := by
    rcases hPorts.2.2.2.2 with hz | ho
    · exact ⟨hz.2.2.2.2.1,hz.2.2.2.2.2.2.1,hz.2.2.2.2.2.2.2.2.1⟩
    · have hbad := ho.1
      omega
  have hp4 : wordPrefix q 4 = [15,3,0,1+9*DecimalDigits.carry q (L-3)] := by
    rw [prefix_four,h0,h1,h2,hTail.1]
  obtain ⟨e,K,he,hKL,hw,hcols,ho,hno4⟩ :=
    acceptedFifteenZeroFlatRelation t L 3 0
      (1+9*DecimalDigits.carry q (L-3)) d hL hd hp4
  let p := columnSum e K
  have hp : Admissible K p := canonical_admissible _ _ _ he
  have himage : wordPrefix (nextColumns p K) 5 =
      [15,3,0,1+9*DecimalDigits.carry q (L-3),9+9*DecimalDigits.carry q (L-4)] := by
    change [nextColumns p K 0,nextColumns p K 1,nextColumns p K 2,
      nextColumns p K 3,nextColumns p K 4] = _
    rw [hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega),
      hcols 3 (by omega),hcols 4 (by omega)]
    change [q 0,q 1,q 2,q 3,q 4] = _
    rw [h0,h1,h2,hTail.1,hTail.2.1]
  have hno5 := nongrowing_prefix p K 5
    [15,3,0,1+9*DecimalDigits.carry q (L-3),9+9*DecimalDigits.carry q (L-4)]
    hp (by omega) ho himage
  have hc := DecimalDigits.carry_bounded q L hq.2.2.1 (L-3) (Nat.sub_le L 3)
  have hb := DecimalDigits.carry_bounded q L hq.2.2.1 (L-4) (Nat.sub_le L 4)
  have hcases := nongrowing_fifteen_three_zero_fifth_cases
    (DecimalDigits.carry q (L-3)) (DecimalDigits.carry q (L-4))
    (wordPrefix p 5) (by omega) (by omega) hTail.2.2 hno5
  exact ⟨hOld,e,K,he,hKL,hw,hcols,ho,hno5,hcases⟩

#print axioms epsilon_zero_unequal_bits_local_witness
#print axioms epsilon_zero_equal_bits_not_forced
#print axioms nongrowing_fifteen_three_zero_fifth_cases
#print axioms actual_zero_theta_epsilon_zero_flat_history
end P196.Direct196Nongrowth.Earlier000OlderZeroThetaEpsilonZeroFlatHistory
