import Lean
import P196.Actual196TwoFourteenPZeroAOneNineNineEleven

/-!
Connected exclusion of the SAME [9,9,11,18] predecessor retained by the
EightFourNineTenBit history. The accepted NineNineEleven mode, three-column
inverse, and exact carry ports are used without reproof.

The two literal terminal substitutions below reuse the accepted
[2,7,7,13] and [4,14,15,6] argument scaffolds from source
bf63f36822535a03a955efab1258b55210a4410a. Their generic balances and
nongrowing inverse are imported accepted theorems; only the connected
fourth values 14 and 8 are new here. No native entry has occurred.
-/
namespace Actual196NineNineElevenEighteenObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196TwoFourteenPZeroAOne

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "nineEighteenPrior%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196TwoFourteenPZeroAOneNineNineEleven
    (`Actual196TwoFourteenPZeroAOne ++ n.getId)))

macro "nineEighteenScalar%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196FourteenSourceEighteenBranch
    (`Actual196FourteenSourceEighteenBranch ++ n.getId)))

private theorem two_seven_seven_fourteen_growing_impossible
    (s : List Nat) (h : OverflowTail [7,7,14] s 11 1 1) : False := by
  obtain ⟨a,z,_s1,_hs1,ha,hz,hy,hv,tail⟩ := overflow_uncons h
  obtain ⟨b,w,_s2,_hs2,hb,hw,hy2,hv2,tail2⟩ := overflow_uncons tail
  obtain ⟨c,r,_s3,_hs3,_hc,hr,hy3,hv3,_tail3⟩ := overflow_uncons tail2
  obtain ⟨heq1,hlow1⟩ := growing_source_balance 2 5 1 a z w
    (by decide) (by decide) (by decide) ha hz hw hy hv hy2
  rw [hlow1,heq1] at hv2
  rw [heq1] at hy2
  obtain ⟨heq2,hlow2⟩ := growing_source_balance 5 2 z b w r
    (by decide) (by decide) hz hb hw hr hy2 hv2 hy3
  rw [hlow1,hlow2,heq2] at hv3
  rw [heq2] at hy3
  have hbound := growing_output_bounds 2 w 14 c r hw hr hy3 hv3
  omega

/-- The old forced-growing [2,7,7] mode cannot emit fourth fourteen. -/

private theorem actual_two_seven_seven_fourteen_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [2,7,7,14]) : False := by
  have ht := Actual196FourteenSourceNineReturnSlice.actual_width_five_three t L d hL hd
  have hp3 := congrArg (List.take 3) hp
  change wordPrefix (columnSum d L) 3 = [2,7,7] at hp3
  obtain ⟨e,K,he,hKL,hw,hcols,ho⟩ :=
    (nineEighteenPrior% actual_two_seven_seven_growing_predecessor) t L d (by omega) (by omega) hd hp3
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hip := (image_four q K L d (by omega) hcols).trans hp
  have hz := short_forward_nongrowing 2 [7,7,14] (by decide) (by decide)
    two_seven_seven_fourteen_growing_impossible q K ha (by change 4 ≤ K; omega) hip
  change DecimalDigits.carry q K = 1 at ho
  omega

private theorem four_fourteen_fifteen_eight_growing_impossible
    (s : List Nat) (h : OverflowTail [14,15,8] s 13 1 1) : False := by
  obtain ⟨a,z,_s1,_hs1,_ha,hz,_hy,hv,_tail⟩ := overflow_uncons h
  have hz' : z = 0 ∨ z = 1 := by omega
  have hmod := Nat.mod_lt (a+1) (by decide : 0 < 10)
  rcases hz' with rfl | rfl <;>
    simp only [SevenColumn.lowDigit] at hv <;> omega

private theorem four_fourteen_fifteen_eight_nongrowing_source
    (s : List Nat) (h : NoOverflow [4,14,15,8] s 0 0) :
    s = [2,7,7,14] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 4 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 2 := by simpa using heq0
  have hz0eq : z0 = 0 := by simpa using hport0
  rw [hlow0,hz0eq] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 14 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 7 := by simpa using heq1
  have hz1eq : z1 = 0 := by simpa using hport1
  rw [hlow1,hz1eq] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 15 a2 0 0 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 7 := by simpa using heq2
  have hz2eq : z2 = 1 := by simpa using hport2
  rw [hlow2,hz2eq] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,_hport3,_hlow3⟩ := nongrowing_inverse_unique 8 a3 0 1 z3
    (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
  have h3 : a3 = 14 := by simpa using heq3
  cases tail3
  rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

private theorem actual_four_fourteen_fifteen_eight_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [4,14,15,8]) : False := by
  have hmode : ∀ q K, Admissible K q → 4 ≤ K →
      wordPrefix (nextColumns q K) 4 = [4,14,15,8] →
      DecimalDigits.carry q K = 0 := by
    intro q K ha hK hprefix
    exact short_forward_nongrowing 4 [14,15,8] (by decide) (by decide)
      four_fourteen_fifteen_eight_growing_impossible q K ha
      (by change 4 ≤ K; omega) hprefix
  obtain ⟨e,K,he,hKL,_hw,_hcols,_ho,hno⟩ :=
    actual_nongrowing_four_relation t L 4 14 15 8 d hL hd hp hmode
  have hs := four_fourteen_fifteen_eight_nongrowing_source _ hno
  exact actual_two_seven_seven_fourteen_impossible (t-1) K e (by omega) he hs

theorem actual_nine_nine_eleven_eighteen_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[9,9,11,18]) : False := by
  have ht := Actual196FourteenSourceNineReturnSlice.actual_width_five_three
    t L d hL hd
  have hp3 := congrArg (List.take 3) hp
  change wordPrefix (columnSum d L) 3=[9,9,11] at hp3
  obtain ⟨e,K,he,hKL,_hw,hmap,ho⟩ :=
    (nineEighteenPrior% actual_nine_nine_large_nongrowing_predecessor)
      t L 11 d (by omega) (by omega) (by decide) hd hp3
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change DecimalDigits.carry q K=0 at ho
  have hip := (image_four q K L d (by omega) hmap).trans hp
  obtain ⟨b,p,hports,hprefix,hD,hemit⟩ :=
    (nineEighteenPrior% nine_nine_eleven_forward_nongrowing_prefix_ports)
      q K 18 ha (by omega) ho hip
  obtain ⟨hb,hpbit,_hbcarry,_hpcarry,_hl1,_hl3,_hr1,_hr2,_hr3,hy⟩ := hports
  have hsource := (nineEighteenScalar% nongrowing_eighteen_source)
    (q 3) 1 (1-b) p hD (by decide) hpbit hy hemit
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hprefix
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hprefix
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hprefix
  change q 0=4 at h0
  change q 1=9+5*b at h1
  change q 2=15 at h2
  have hbits : b=0 ∨ b=1 := by omega
  rcases hbits with hb0 | hb1
  · have hD18 : q 3=18 := by simpa only [hb0] using hsource.1
    have hs : wordPrefix q 4=[4,9,15,18] := by
      rw [prefix_four,h0,h1,h2,hD18,hb0]
    have htime := Actual196FourteenSourceNineReturnSlice.actual_width_five_three
      (t-1) K e (by omega) he
    exact (nineEighteenPrior% actual_four_nine_fifteen_large_impossible)
      (t-1) K 18 e htime (by omega) (by decide) he hs
  · have hD8 : q 3=8 := by simpa only [hb1] using hsource.1
    have hs : wordPrefix q 4=[4,14,15,8] := by
      rw [prefix_four,h0,h1,h2,hD8,hb1]
    exact actual_four_fourteen_fifteen_eight_impossible
      (t-1) K e (by omega) he hs

end Actual196NineNineElevenEighteenObstruction

#print axioms Actual196NineNineElevenEighteenObstruction.actual_nine_nine_eleven_eighteen_impossible
