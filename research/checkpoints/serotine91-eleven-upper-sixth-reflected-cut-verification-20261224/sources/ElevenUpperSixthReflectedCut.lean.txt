import P196.Direct196Nongrowth.ElevenIncomingSixthCorridor

/-! Exact upper-endpoint carry restriction by inward induction.
Source-only until original native acceptance. -/
namespace P196.Direct196Nongrowth.ElevenUpperSixthReflectedCut
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem next_agrees
    (n : Nat) (e d : Nat → Nat) (W L : Nat)
    (he : Canonical n e W) (hd : Canonical (step n) d L) :
    nextWidth (columnSum e W) W = L ∧
      ∀ i, i < L → nextColumns (columnSum e W) W i = columnSum d L i := by
  let q := columnSum e W
  obtain ⟨f,hf,hrep⟩ := representation_next n e q W he (fun _ _ => rfl)
  obtain ⟨hw,hcols⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (step n) f d (nextWidth q W) L hf hd
  refine ⟨hw,?_⟩
  intro i hi
  exact (hrep i (by omega)).symm.trans (hcols i (by omega))

theorem opposed_nines_force_zero_next_carry
    (q : Nat → Nat) (W : Nat)
    (ha : Admissible W q) (hg : carry q W = 1)
    (i : Nat) (hi1 : 1 ≤ i) (hiW : i ≤ W)
    (hprev : q (i-1) = 9) (hlow : carry q i = 0)
    (hhigh : carry q (W-i+1) = 1) :
    carry (nextColumns q W) (W-i+1) = 0 := by
  let U := nextColumns q W
  have hU : Admissible (W+1) U := by
    have hx := NormalizationBridge.admissible_next q W ha
    simpa only [nextWidth,hg,Nat.one_ne_zero,if_false] using hx
  have aux : ∀ n, ∀ a, W-a = n → 1 ≤ a → a ≤ W →
      q (a-1) = 9 → carry q a = 0 → carry q (W-a+1) = 1 →
      carry U (W-a+1) = 0 := by
    intro n
    induction n with
    | zero =>
      intro a hn _ha1 haW _hprev hlo _hhi
      have haeq : a = W := by omega
      rw [haeq] at hlo
      omega
    | succ n ih =>
      intro a hn ha1 haW hprevA hlo hhi
      have haLt : a < W := by omega
      have hinnerBound := carry_bounded q W ha.2.2.1 (W-a) (Nat.sub_le W a)
      have hprevBack := (folded_carry_transition q W (a-1)
        (by omega) ha.2.2.2.1).2
      have iprev : W-(a-1) = W-a+1 := by omega
      have jprev : W-1-(a-1) = W-a := by omega
      rw [iprev,jprev,hprevA,hhi] at hprevBack
      have hinner : carry q (W-a) = 1 := by omega
      have hnextBound := carry_bounded q W ha.2.2.1
        (W-1-a) (by omega)
      have hback := (folded_carry_transition q W a haLt ha.2.2.2.1).2
      rw [hinner] at hback
      have hqa : 9 ≤ q a := by omega
      have hqa18 := ha.2.2.1 a haLt
      have hemit := next_column_overflow_interior q W a
        (by omega) haLt ha.2.2.2.1 hg
      change U a + 10 * (carry q (a+1) + carry q (W-a+1)) =
        q a + q (a-1) + carry q a + carry q (W-a) at hemit
      rw [hprevA,hlo,hhi,hinner] at hemit
      have hlowRec : carry q (a+1) = (q a + carry q a) / 10 := rfl
      rw [hlo,Nat.add_zero] at hlowRec
      have hUbound := carry_bounded U (W+1) hU.2.2.1
        (W-a) (by omega)
      have hsym : U (W-a) = U a := by
        have hs := hU.2.2.2.1 a (by omega)
        have hi : W+1-1-a = W-a := by omega
        rw [hi] at hs
        exact hs.symm
      have hrec : carry U (W-a+1) =
          (U (W-a) + carry U (W-a)) / 10 := rfl
      rw [hsym] at hrec
      by_cases hqa9 : q a = 9
      · have hlowNext : carry q (a+1) = 0 := by omega
        have hidx : W-(a+1)+1 = W-a := by omega
        have hprevNext : q (a+1-1) = 9 := by
          simpa only [Nat.add_sub_cancel] using hqa9
        have hhighNext : carry q (W-(a+1)+1) = 1 := by
          simpa only [hidx] using hinner
        have hz := ih (a+1) (by omega) (by omega) (by omega)
          hprevNext hlowNext hhighNext
        rw [hidx] at hz
        omega
      · have hqa10 : 10 ≤ q a := by omega
        have hlowNext : carry q (a+1) = 1 := by omega
        have hsmall : U a ≤ 8 := by omega
        omega
  exact aux (W-i) i rfl hi1 hiW hprev hlow hhigh

theorem actual196_upper_endpoint_reflected_zero
    (t : Nat) (d : Nat → Nat) (L r : Nat)
    (hd : Canonical (orbit 196 t) d L)
    (hL : 6 ≤ L) (hr0 : 5 ≤ r) (hr1 : r ≤ 8)
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4] = [1,7,15,11,r])
    (hmax : columnSum d L 5 = r+8) :
    carry (columnSum d L) (L-6) = 0 := by
  obtain ⟨a,e,V,W,_ha,he,hFifth,hidentity,_hlower,_hupper⟩ :=
    ElevenIncomingSixthCorridor.actual196_sixth_corridor
      t d L r hd hL hr0 hr1 hcurrent
  obtain ⟨_hV,hW,_hWV,hLW,hinc,_hprefix,_hga,hc5,_hb4,_hcases⟩ := hFifth
  let q := columnSum e W
  have hadm : Admissible W q :=
    NormalizationBridge.canonical_admissible (orbit 196 (t-1)) e W he
  have hg : carry q W = 1 := hinc.2.2.1
  change carry q 5 = 0 at hc5
  change columnSum d L 5 = output q 5 + (r-2) + carry q (W-5) at hidentity
  have houtBound := output_bounded q 5
  have hbackBound := carry_bounded q W hadm.2.2.1 (W-5) (Nat.sub_le W 5)
  have hout9 : output q 5 = 9 := by omega
  have hback1 : carry q (W-5) = 1 := by omega
  have hqBound := hadm.2.2.1 5 (by omega)
  have heq := column_equation q 5
  rw [hc5,hout9] at heq
  have hq5 : q 5 = 9 := by omega
  have hc6 : carry q 6 = 0 := by
    change (q 5 + carry q 5) / 10 = 0
    simp [hq5,hc5]
  have hidx : W-6+1 = W-5 := by omega
  have hhigh : carry q (W-6+1) = 1 := by
    simpa only [hidx] using hback1
  have hz := opposed_nines_force_zero_next_carry q W hadm hg 6
    (by decide) (by omega) hq5 hc6 hhigh
  have hzero : carry (nextColumns q W) (W-5) = 0 := by
    simpa only [hidx] using hz
  have ht : 1 ≤ t := by
    by_cases h : 1 ≤ t
    · exact h
    · have h0 : columnSum d L 0 = 1 := by
        simpa using congrArg (fun xs : List Nat => xs[0]!) hcurrent
      exact False.elim
        ((Prefix17159AfterFive.actual196_before_five_outer_ne_one
          t (by omega) d L hd) h0)
  have hstep : step (orbit 196 (t-1)) = orbit 196 t := by
    change orbit 196 (t-1+1) = orbit 196 t
    rw [show t-1+1 = t by omega]
  have hdStep : Canonical (step (orbit 196 (t-1))) d L := by
    rw [hstep]
    exact hd
  have hcols := (next_agrees (orbit 196 (t-1)) e d W L he hdStep).2
  have hcarry := carry_congr_upto (nextColumns q W) (columnSum d L)
    L hcols (L-6) (Nat.sub_le L 6)
  have hcurrentIndex : L-6 = W-5 := by omega
  rw [hcurrentIndex] at hcarry
  rw [hcurrentIndex]
  exact hcarry.symm.trans hzero

#print axioms opposed_nines_force_zero_next_carry
#print axioms actual196_upper_endpoint_reflected_zero

end P196.Direct196Nongrowth.ElevenUpperSixthReflectedCut
