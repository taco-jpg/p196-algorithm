import Lean
import P196.Actual196TwoFourteenPZeroAOneTenFourteenZero
import P196.Actual196FifteenZeroSixteenSixNineObstruction

/-!
Continue the actual [9,9,11,9*z] row on its SAME nongrowing predecessor.
The accepted NineNineEleven frame supplies all first-three-cell ports.
The accepted zero/nine boundary interfaces and actual [4,9,15,U>=13]
obstruction force the second-prefix bit to equal z. The fourth source
is 9 or 4, with the 4 choice permitted only when z=1.
Both z branches and the exceptional source-nine choice remain.
No scalar boundary lemma is reproved and no whole original arm is excluded.
-/
namespace Actual196NineNineElevenNineBitHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
open Actual196TwoFourteenPZeroAOne

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "nineBitPrior%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196TwoFourteenPZeroAOneNineNineEleven
    (`Actual196TwoFourteenPZeroAOne ++ n.getId)))

macro "nineBitBoundary%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196TwoFourteenPZeroAOneTenFourteenZero
    (`Actual196TwoFourteenPZeroAOne ++ n.getId)))

macro "nineBitLower%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196FifteenZeroSixteenSixNineObstruction
    (`Actual196FifteenZeroSixteenSixNineObstruction ++ n.getId)))

private theorem actual_nine_bit_correlated_source
    (t K z b p : Nat) (e : Nat → Nat)
    (hz : z<2) (hb : b<2) (hp : p<2) (hK : 5≤K)
    (he : Canonical (orbit 196 t) e K)
    (hprefix : wordPrefix (columnSum e K) 3=[4,9+5*b,15])
    (hD : columnSum e K 3<19)
    (hy : SevenColumn.carry (columnSum e K 3) p=1-b)
    (hv : 9*z=SevenColumn.lowDigit (columnSum e K 3) 1+
      SevenColumn.lowDigit (columnSum e K 3) p) :
    ∃ w, w<2 ∧ w≤z ∧ b=z ∧ p=1-z ∧
      columnSum e K 3=9-5*w ∧
      SevenColumn.carry (columnSum e K 3) 1=1-w := by
  have hbc : b=0 ∨ b=1 := by omega
  have hzc : z=0 ∨ z=1 := by omega
  rcases hzc with hz0 | hz1
  · have hzero : 0=SevenColumn.lowDigit (columnSum e K 3) 1+
        SevenColumn.lowDigit (columnSum e K 3) p := by
      simpa only [hz0,Nat.mul_zero] using hv
    have hb0 : b=0 := by
      rcases hbc with hb0 | hb1
      · exact hb0
      · have hy0 : SevenColumn.carry (columnSum e K 3) p=0 := by
          simpa only [hb1] using hy
        exact False.elim
          ((kOneMainAccepted% nongrowing_zero_lower_one_impossible)
            (columnSum e K 3) p hy0 hzero)
    have hy1 : SevenColumn.carry (columnSum e K 3) p=1 := by
      simpa only [hb0,Nat.sub_zero] using hy
    obtain ⟨hD9,hp1,hlo1⟩ :=
      (nineBitBoundary% nongrowing_zero_lower_one_one_boundary)
        (columnSum e K 3) p hp hy1 hzero
    exact ⟨0,by decide,by omega,by omega,by omega,hD9,hlo1⟩
  · have hnine : 9=SevenColumn.lowDigit (columnSum e K 3) 1+
        SevenColumn.lowDigit (columnSum e K 3) p := by
      simpa only [hz1,Nat.mul_one] using hv
    have hb1 : b=1 := by
      rcases hbc with hb0 | hb1
      · have hy1 : SevenColumn.carry (columnSum e K 3) p=1 := by
          simpa only [hb0,Nat.sub_zero] using hy
        obtain ⟨hD14,_hp0,_hlo1⟩ :=
          (nineBitBoundary% nine_lower_one_one_boundary)
            (columnSum e K 3) p hD hp hy1 hnine
        have hp3 : wordPrefix (columnSum e K) 3=[4,9,15] := by
          simpa only [hb0,Nat.mul_zero,Nat.add_zero] using hprefix
        have h0 := congrArg (fun s : List Nat => s.getD 0 0) hp3
        have h1 := congrArg (fun s : List Nat => s.getD 1 0) hp3
        have h2 := congrArg (fun s : List Nat => s.getD 2 0) hp3
        change columnSum e K 0=4 at h0
        change columnSum e K 1=9 at h1
        change columnSum e K 2=15 at h2
        have hp4 : wordPrefix (columnSum e K) 4=[4,9,15,14] := by
          rw [prefix_four,h0,h1,h2,hD14]
        have ht3 :=
          Actual196FourteenSourceNineReturnSlice.actual_width_five_three
            t K e hK he
        exact False.elim
          ((nineBitPrior% actual_four_nine_fifteen_large_impossible)
            t K 14 e ht3 hK (by decide) he hp4)
      · exact hb1
    have hy0 : SevenColumn.carry (columnSum e K 3) p=0 := by
      simpa only [hb1] using hy
    obtain ⟨hp0,hcases⟩ := (nineBitLower% nongrowing_nine_lower_one)
      (columnSum e K 3) p hp hy0 hnine
    rcases hcases with ⟨hD4,hlo0⟩ | ⟨hD9,hlo1⟩
    · exact ⟨1,by decide,by omega,by omega,by omega,hD4,hlo0⟩
    · exact ⟨0,by decide,by omega,by omega,by omega,hD9,hlo1⟩

def NineNineElevenNineBitHistory
    (t L z : Nat) (d : Nat → Nat) : Prop :=
  z<2 ∧ 4≤t ∧ 5≤L ∧ ∃ (e : Nat → Nat) (K w : Nat),
    Canonical (orbit 196 (t-1)) e K ∧ K=L ∧ 5≤K ∧ t-1<t ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K=0 ∧ w<2 ∧ w≤z ∧
    NineNineElevenNongrowingPorts (columnSum e K) K z (1-z) ∧
    wordPrefix (columnSum e K) 4=[4,9+5*z,15,9-5*w] ∧
    DecimalDigits.carry (columnSum e K) 4=1-w ∧
    9*z=SevenColumn.lowDigit (columnSum e K 3) 1+
      SevenColumn.lowDigit (columnSum e K 3) (1-z)

theorem actual_nine_nine_eleven_nine_bit_history
    (t L z : Nat) (d : Nat → Nat) (hL : 5≤L) (hz : z<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[9,9,11,9*z]) :
    NineNineElevenNineBitHistory t L z d := by
  have ht := actual_width_four_positive t L d (by omega) hd
  have hp3 := congrArg (List.take 3) hp
  change wordPrefix (columnSum d L) 3=[9,9,11] at hp3
  obtain ⟨e,K,he,hKL,hw,hm,ho⟩ :=
    (nineBitPrior% actual_nine_nine_large_nongrowing_predecessor)
      t L 11 d ht (by omega) (by decide) hd hp3
  let q := columnSum e K
  have hK : 5≤K := by omega
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hip := (image_four q K L d (by omega) hm).trans hp
  obtain ⟨b,p,hports,hprefix,hD,hv⟩ :=
    (nineBitPrior% nine_nine_eleven_forward_nongrowing_prefix_ports)
      q K (9*z) ha (by omega) ho hip
  have hports_all := hports
  obtain ⟨hb,hpbit,_hbdef,_hpdef,_hc1,hc3,_hr1,_hr2,_hr3,hy⟩ := hports
  obtain ⟨w,hwbit,hwz,hbz,hpeq,hDval,hlow⟩ :=
    actual_nine_bit_correlated_source (t-1) K z b p e
      hz hb hpbit hK he hprefix hD hy hv
  have hports_new : NineNineElevenNongrowingPorts q K z (1-z) := by
    simpa only [hbz,hpeq] using hports_all
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hprefix
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hprefix
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hprefix
  change q 0=4 at h0
  change q 1=9+5*b at h1
  change q 2=15 at h2
  have h1z : q 1=9+5*z := by simpa only [hbz] using h1
  have hDq : q 3 = 9-5*w := hDval
  have hpq : wordPrefix q 4=[4,9+5*z,15,9-5*w] := by
    rw [prefix_four,h0,h1z,h2,hDq]
  have hc4 : DecimalDigits.carry q 4=1-w := by
    change SevenColumn.carry (q 3) (DecimalDigits.carry q 3)=1-w
    rw [hc3]
    exact hlow
  have hemission : 9*z=SevenColumn.lowDigit (q 3) 1+
      SevenColumn.lowDigit (q 3) (1-z) := by
    simpa only [hpeq] using hv
  have htime :=
    Actual196FourteenSourceNineReturnSlice.actual_width_five_three
      (t-1) K e hK he
  exact ⟨hz,by omega,hL,e,K,w,he,hKL,hK,by omega,hw,hm,ho,
    hwbit,hwz,hports_new,hpq,hc4,hemission⟩

end Actual196NineNineElevenNineBitHistory

#print axioms Actual196NineNineElevenNineBitHistory.actual_nine_nine_eleven_nine_bit_history
