import P196.Direct196Nongrowth.HighSeventeenZeroForwardGuard
import P196.Direct196Nongrowth.Actual

/-!
SOURCE_ONLY_UNCOMPILED. The exact SAME actual future palindrome supplies guards7/8 to the high17 zero forward profile. Original canonical7 callers are unchanged. Complete private actual seven-step guard transport is retained literally from the prior high consumer; no arbitrary finite word, tail or added caller guard is introduced.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
open Direct196Nongrowth
namespace P196.Direct196Nongrowth.HighSeventeenZeroActualGuard

private theorem nongrowing_columns_congr
    (q r : Nat → Nat) (N : Nat)
    (h : ∀ i, i<N → q i=r i)
    (hq : carry q N=0) (hr : carry r N=0) :
    ∀ i, i<N → nextColumns q N i=nextColumns r N i := by
  intro i hi
  have hMirror : N-1-i<N := by omega
  simpa only [nextColumns, hq, hr, if_true, columnSum, reflected] using
    congrArg₂ (fun a b : Nat => a+b)
      (output_congr_upto q r N h i hi)
      (output_congr_upto q r N h (N-1-i) hMirror)


private theorem actual_seven_step_guards
    (t W : Nat) (f v : Nat → Nat)
    (ht : 3≤t) (hf : Canonical (orbit 196 (t-3)) f W)
    (hSame : iterPairs (columnSum f W) W 7=(W+4,v))
    (hvZero : carry v (W+4)=0)
    (hvOneZero : carry (nextColumns v (W+4)) (W+4)=0)
    (hvTwoZero : carry (nextColumns (nextColumns v (W+4)) (W+4)) (W+4)=0)
    (hPal : Palindrome (orbit 196 (t+7))) :
    ∀ i, i<W+4 →
      _root_.Direct196Nongrowth.DoubleLowGuard (v i)
        (carry v i+carry v (W+4-1-i))
        (carry (nextColumns v (W+4)) i+
          carry (nextColumns v (W+4)) (W+4-1-i)) := by
  obtain ⟨s,hs,hRep⟩ := iterPairs_representation
    (orbit 196 (t-3)) f (columnSum f W) W 7 hf (fun _ _ => rfl)
  have hWidth := congrArg (fun st : Nat × (Nat → Nat) => st.1) hSame
  rw [hWidth] at hs hRep
  have hTime : t-3+7=t+4 := by omega
  have hsAt : Canonical (orbit 196 (t+4)) s (W+4) := by
    have h := hs
    rw [← LychrelCertificates.orbit_add, hTime] at h
    exact h
  have hFinite : ∀ i, i<W+4 → columnSum s (W+4) i=v i := by
    intro i hi
    have he := hRep i hi
    simpa only [hSame] using he
  have hsZero : carry (columnSum s (W+4)) (W+4)=0 :=
    (carry_congr_upto (columnSum s (W+4)) v (W+4) hFinite
      (W+4) (Nat.le_refl _)).trans hvZero
  have hFiniteOne := nongrowing_columns_congr
    (columnSum s (W+4)) v (W+4) hFinite hsZero hvZero
  have hsOneZero :
      carry (nextColumns (columnSum s (W+4)) (W+4)) (W+4)=0 :=
    (carry_congr_upto
      (nextColumns (columnSum s (W+4)) (W+4))
      (nextColumns v (W+4)) (W+4) hFiniteOne
      (W+4) (Nat.le_refl _)).trans hvOneZero
  have hFiniteTwo := nongrowing_columns_congr
    (nextColumns (columnSum s (W+4)) (W+4))
    (nextColumns v (W+4)) (W+4) hFiniteOne hsOneZero hvOneZero
  have hsTwoZero :
      carry (nextColumns
        (nextColumns (columnSum s (W+4)) (W+4)) (W+4)) (W+4)=0 :=
    (carry_congr_upto
      (nextColumns (nextColumns (columnSum s (W+4)) (W+4)) (W+4))
      (nextColumns (nextColumns v (W+4)) (W+4)) (W+4) hFiniteTwo
      (W+4) (Nat.le_refl _)).trans hvTwoZero
  have hPalAt : Palindrome (orbit 196 ((t+4)+3)) := by
    simpa only [Nat.add_assoc] using hPal
  have hGuards :=
    (_root_.Direct196Nongrowth.Actual.three_nongrowth_palindrome_iff
      (t+4) (W+4) s hsAt hsZero hsOneZero hsTwoZero).mp hPalAt
  intro i hi
  have hm : W+4-1-i<W+4 := by omega
  have hl := carry_congr_upto (columnSum s (W+4)) v (W+4)
    hFinite i (Nat.le_of_lt hi)
  have hb := carry_congr_upto (columnSum s (W+4)) v (W+4)
    hFinite (W+4-1-i) (Nat.le_of_lt hm)
  have hnl := carry_congr_upto
    (nextColumns (columnSum s (W+4)) (W+4)) (nextColumns v (W+4)) (W+4)
    hFiniteOne i (Nat.le_of_lt hi)
  have hnb := carry_congr_upto
    (nextColumns (columnSum s (W+4)) (W+4)) (nextColumns v (W+4)) (W+4)
    hFiniteOne (W+4-1-i) (Nat.le_of_lt hm)
  have hg := hGuards i hi
  rw [hFinite i hi,hl,hb,hnl,hnb] at hg
  exact hg


theorem actual_high_seventeen_double_zero_initial_growth
    (t W : Nat) (f : Nat → Nat) (ht : 3≤t)
    (hf : Canonical (orbit 196 (t-3)) f W) (hRoom : 9≤W)
    (hPrefix : [columnSum f W 0,columnSum f W 1,columnSum f W 2,
      columnSum f W 3,columnSum f W 4,columnSum f W 5,
      columnSum f W 6]=[18,16,13,5,17,6,9]) :
    columnSum f W 7=17 → columnSum f W 8=0 → columnSum f W 9=0 →
    let ff := columnSum f W
    let a := nextColumns ff W
    let e := nextColumns a (W+1)
    let d := nextColumns e (W+2)
    12≤W ∧
    carry ff W=1 ∧ carry a (W+1)=1 ∧ carry e (W+2)=1 ∧
    Admissible (W+1) a ∧ Admissible (W+2) e ∧ Admissible (W+3) d ∧
    a 8=8 ∧ e 8=15 ∧ a 9=0 ∧ e 9=8 ∧
    carry ff 10=0 ∧ carry a 10=0 ∧ carry e 10=0 := by
  intro hF7 hF8 hF9
  have _hOriginalTime : 3≤t := ht
  let ff := columnSum f W
  let a := nextColumns ff W
  let e := nextColumns a (W+1)
  let d := nextColumns e (W+2)
  change 12≤W ∧
    carry ff W=1 ∧ carry a (W+1)=1 ∧ carry e (W+2)=1 ∧
    Admissible (W+1) a ∧ Admissible (W+2) e ∧ Admissible (W+3) d ∧
    a 8=8 ∧ e 8=15 ∧ a 9=0 ∧ e 9=8 ∧
    carry ff 10=0 ∧ carry a 10=0 ∧ carry e 10=0
  have hAdm := NormalizationBridge.canonical_admissible
    (orbit 196 (t-3)) f W hf
  have hF0 : columnSum f W 0=18 := by
    exact congrArg (fun xs : List Nat => xs[0]?.getD 0) hPrefix
  have hF1 : columnSum f W 1=16 := by
    exact congrArg (fun xs : List Nat => xs[1]?.getD 0) hPrefix
  have hRoom12 : 12≤W := by
    apply Classical.byContradiction
    intro hSmall
    have hCases : W=9 ∨ W=10 ∨ W=11 := by omega
    rcases hCases with hNine | hTen | hEleven
    · have hSym := hAdm.2.2.2.1 0 (by omega)
      have hMirror : W-1-0=8 := by omega
      rw [hMirror] at hSym
      omega
    · have hSym := hAdm.2.2.2.1 0 (by omega)
      have hMirror : W-1-0=9 := by omega
      rw [hMirror] at hSym
      omega
    · have hSym := hAdm.2.2.2.1 1 (by omega)
      have hMirror : W-1-1=9 := by omega
      rw [hMirror] at hSym
      omega
  have hPhysical :=
    HighSeventeenZeroForwardGuard.high_seventeen_double_zero_initial_growth
      (columnSum f W) W hAdm hRoom12 hPrefix hF7 hF8 hF9
  exact ⟨hRoom12,hPhysical⟩

#print axioms actual_high_seventeen_double_zero_initial_growth

theorem actual_seven_step_guards_public
    (t W : Nat) (f v : Nat → Nat)
    (ht : 3≤t) (hf : Canonical (orbit 196 (t-3)) f W)
    (hSame : iterPairs (columnSum f W) W 7=(W+4,v))
    (hvZero : carry v (W+4)=0)
    (hvOneZero : carry (nextColumns v (W+4)) (W+4)=0)
    (hvTwoZero : carry (nextColumns (nextColumns v (W+4)) (W+4)) (W+4)=0)
    (hPal : Palindrome (orbit 196 (t+7))) :
    ∀ i, i<W+4 →
      _root_.Direct196Nongrowth.DoubleLowGuard (v i)
        (carry v i+carry v (W+4-1-i))
        (carry (nextColumns v (W+4)) i+
          carry (nextColumns v (W+4)) (W+4-1-i)) := by
  exact actual_seven_step_guards t W f v ht hf hSame hvZero hvOneZero hvTwoZero hPal

#print axioms actual_seven_step_guards_public

end P196.Direct196Nongrowth.HighSeventeenZeroActualGuard
