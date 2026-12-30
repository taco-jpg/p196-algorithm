import P196.Direct196Nongrowth.ThreeGrowingNineSmallFollowing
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


theorem actual_high_seventeen_zero_guard_profiles
    (t W : Nat) (f : Nat → Nat) (ht : 3≤t)
    (hf : Canonical (orbit 196 (t-3)) f W) (hRoom : 9≤W)
    (hPrefix : [columnSum f W 0,columnSum f W 1,columnSum f W 2,
      columnSum f W 3,columnSum f W 4,columnSum f W 5,
      columnSum f W 6]=[18,16,13,5,17,6,9]) :
    Palindrome (orbit 196 (t+7)) →
    columnSum f W 7=17 → columnSum f W 8=0 →
    let ff := columnSum f W
    let N := W+3
    let a := nextColumns ff W
    let e := nextColumns a (W+1)
    let d := nextColumns e (W+2)
    let u := nextColumns d N
    let r := nextColumns u N
    let q := nextColumns r N
    let s := nextColumns q N
    let v := nextColumns s (N+1)
    iterPairs ff W 7=(N+1,s) ∧ Admissible (N+1) s ∧
    carry s (N+1)=0 ∧ carry v (N+1)=0 ∧
    carry (nextColumns v (N+1)) (N+1)=0 ∧
    d 7=8 ∧ d 8=11 ∧ u 7=17 ∧ r 7=14 ∧ q 7=9 ∧
    s 7=14 ∧ carry s 7=1 ∧ carry s 8=1 ∧
    s 8=1+4*backCarry d N 9+2*backCarry u N 9+backCarry r N 9 ∧
    ((backCarry d N 9=0 ∧ backCarry u N 9=1 ∧ backCarry r N 9=1 ∧ s 8=4) ∨
     (backCarry d N 9=1 ∧ backCarry u N 9=0 ∧ backCarry r N 9=0 ∧ s 8=5) ∨
     (backCarry d N 9=1 ∧ backCarry u N 9=0 ∧ backCarry r N 9=1 ∧ s 8=6)) := by
  intro hPal hF7 hF8
  let ff := columnSum f W
  let N := W+3
  let a := nextColumns ff W
  let e := nextColumns a (W+1)
  let d := nextColumns e (W+2)
  let u := nextColumns d N
  let r := nextColumns u N
  let q := nextColumns r N
  let s := nextColumns q N
  let v := nextColumns s (N+1)
  change iterPairs ff W 7=(N+1,s) ∧ Admissible (N+1) s ∧
    carry s (N+1)=0 ∧ carry v (N+1)=0 ∧
    carry (nextColumns v (N+1)) (N+1)=0 ∧
    d 7=8 ∧ d 8=11 ∧ u 7=17 ∧ r 7=14 ∧ q 7=9 ∧
    s 7=14 ∧ carry s 7=1 ∧ carry s 8=1 ∧
    s 8=1+4*backCarry d N 9+2*backCarry u N 9+backCarry r N 9 ∧
    ((backCarry d N 9=0 ∧ backCarry u N 9=1 ∧ backCarry r N 9=1 ∧ s 8=4) ∨
     (backCarry d N 9=1 ∧ backCarry u N 9=0 ∧ backCarry r N 9=0 ∧ s 8=5) ∨
     (backCarry d N 9=1 ∧ backCarry u N 9=0 ∧ backCarry r N 9=1 ∧ s 8=6))
  have hAdm := NormalizationBridge.canonical_admissible
    (orbit 196 (t-3)) f W hf
  have hPhysical := HighSeventeenZeroForwardGuard.high_seventeen_zero_forward_guard_profiles
    (columnSum f W) W hAdm hRoom hPrefix hF7 hF8
  rcases hPhysical with
    ⟨hSame,hS,hSNg,hVNg,hWNg,hD7,hD8,hU7,hR7,hQ7,hS7,hSLow7,hSLow8,hS8,hRestrict⟩
  have hSameActual : iterPairs (columnSum f W) W 7=(W+4,s) := by
    simpa only [N,Nat.add_assoc] using hSame
  have hGuards := actual_seven_step_guards t W f s ht hf hSameActual
    hSNg hVNg hWNg hPal
  have hPorts := hRestrict (hGuards 7 (by omega)) (hGuards 8 (by omega))
  exact ⟨hSame,hS,hSNg,hVNg,hWNg,hD7,hD8,hU7,hR7,hQ7,hS7,hSLow7,hSLow8,hS8,hPorts⟩



theorem actual_high_seventeen_double_zero_restrictions
    (t W : Nat) (f : Nat → Nat) (ht : 3≤t)
    (hf : Canonical (orbit 196 (t-3)) f W) (hRoom : 9≤W)
    (hPrefix : [columnSum f W 0,columnSum f W 1,columnSum f W 2,
      columnSum f W 3,columnSum f W 4,columnSum f W 5,
      columnSum f W 6]=[18,16,13,5,17,6,9]) :
    Palindrome (orbit 196 (t+7)) →
    columnSum f W 7=17 → columnSum f W 8=0 → columnSum f W 9=0 →
    let ff := columnSum f W
    let N := W+3
    let a := nextColumns ff W
    let e := nextColumns a (W+1)
    let d := nextColumns e (W+2)
    let u := nextColumns d N
    let r := nextColumns u N
    let q := nextColumns r N
    let s := nextColumns q N
    let v := nextColumns s (N+1)
    iterPairs ff W 7=(N+1,s) ∧ Admissible (N+1) s ∧
    carry s (N+1)=0 ∧ carry v (N+1)=0 ∧
    carry (nextColumns v (N+1)) (N+1)=0 ∧
    (ff 10=9 ∨ ff 10=18) ∧ d 10=9 ∧ d 11≤1 ∧ s 9=15 ∧ s 10=16 := by
  intro hPal hF7 hF8 hF9
  let ff := columnSum f W
  let N := W+3
  let a := nextColumns ff W
  let e := nextColumns a (W+1)
  let d := nextColumns e (W+2)
  let u := nextColumns d N
  let r := nextColumns u N
  let q := nextColumns r N
  let s := nextColumns q N
  let v := nextColumns s (N+1)
  change iterPairs ff W 7=(N+1,s) ∧ Admissible (N+1) s ∧
    carry s (N+1)=0 ∧ carry v (N+1)=0 ∧
    carry (nextColumns v (N+1)) (N+1)=0 ∧
    (ff 10=9 ∨ ff 10=18) ∧ d 10=9 ∧ d 11≤1 ∧ s 9=15 ∧ s 10=16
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
    HighSeventeenZeroForwardGuard.high_seventeen_double_zero_following_restrictions
      (columnSum f W) W hAdm hRoom12 hPrefix hF7 hF8 hF9
  rcases hPhysical with ⟨hSame,hS,hSNg,hVNg,hWNg,hRestrict⟩
  have hSameActual : iterPairs (columnSum f W) W 7=(W+4,s) := by
    simpa only [N,Nat.add_assoc] using hSame
  have hGuards := actual_seven_step_guards t W f s ht hf hSameActual
    hSNg hVNg hWNg hPal
  have hPorts := hRestrict
    (hGuards 7 (by omega)) (hGuards 8 (by omega)) (hGuards 10 (by omega))
  exact ⟨hSame,hS,hSNg,hVNg,hWNg,hPorts⟩


#print axioms actual_high_seventeen_double_zero_restrictions

#print axioms actual_high_seventeen_zero_guard_profiles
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

theorem actual_high_seventeen_double_zero_next_profiles
    (t W : Nat) (f : Nat → Nat) (ht : 3≤t)
    (hf : Canonical (orbit 196 (t-3)) f W) (hRoom : 9≤W)
    (hPrefix : [columnSum f W 0,columnSum f W 1,columnSum f W 2,
      columnSum f W 3,columnSum f W 4,columnSum f W 5,
      columnSum f W 6]=[18,16,13,5,17,6,9]) :
    Palindrome (orbit 196 (t+7)) →
    columnSum f W 7=17 → columnSum f W 8=0 → columnSum f W 9=0 →
    columnSum f W 10=9 →
    let ff := columnSum f W
    let a := nextColumns ff W
    let e := nextColumns a (W+1)
    let d := nextColumns e (W+2)
    13≤W ∧
    (ff 11=0 ∨ ff 11=1 ∨ ff 11=9) ∧
    (ff 11=0 →
      a 10=9 ∧ e 10=10 ∧ a 11=9 ∧ e 11=9 ∧
      d 11=backCarry e (W+2) 11 ∧
      backCarry ff W 10=0 ∧ backCarry a (W+1) 10=1 ∧
      backCarry a (W+1) 11=1) ∧
    (ff 11=1 →
      a 10=9 ∧ e 10=10 ∧ a 11=10 ∧ e 11=0 ∧ d 11=1 ∧
      backCarry ff W 10=0 ∧ backCarry a (W+1) 10=1 ∧
      backCarry a (W+1) 11=1) ∧
    (ff 11=9 →
      a 10=10 ∧ e 10=1 ∧ a 11=9 ∧ e 11=0 ∧ d 11=1 ∧
      backCarry ff W 10=1 ∧ backCarry a (W+1) 10=1 ∧
      backCarry a (W+1) 11=0) := by
  intro hPal hF7 hF8 hF9 hF10
  let ff := columnSum f W
  let a := nextColumns ff W
  let e := nextColumns a (W+1)
  let d := nextColumns e (W+2)
  change 13≤W ∧
    (ff 11=0 ∨ ff 11=1 ∨ ff 11=9) ∧
    (ff 11=0 →
      a 10=9 ∧ e 10=10 ∧ a 11=9 ∧ e 11=9 ∧
      d 11=backCarry e (W+2) 11 ∧
      backCarry ff W 10=0 ∧ backCarry a (W+1) 10=1 ∧
      backCarry a (W+1) 11=1) ∧
    (ff 11=1 →
      a 10=9 ∧ e 10=10 ∧ a 11=10 ∧ e 11=0 ∧ d 11=1 ∧
      backCarry ff W 10=0 ∧ backCarry a (W+1) 10=1 ∧
      backCarry a (W+1) 11=1) ∧
    (ff 11=9 →
      a 10=10 ∧ e 10=1 ∧ a 11=9 ∧ e 11=0 ∧ d 11=1 ∧
      backCarry ff W 10=1 ∧ backCarry a (W+1) 10=1 ∧
      backCarry a (W+1) 11=0)
  have hSeed := actual_high_seventeen_double_zero_initial_growth
    t W f ht hf hRoom hPrefix hF7 hF8 hF9
  rcases hSeed with
    ⟨hRoom12,hFG,hAG,hEG,hA,hE,_hD,_hA8,_hE8,hA9,hE9,hFLow10,hALow10,hELow10⟩
  have hZero := actual_high_seventeen_double_zero_restrictions
    t W f ht hf hRoom hPrefix hPal hF7 hF8 hF9
  rcases hZero with
    ⟨_hSame,_hS,_hSNg,_hVNg,_hWNg,_hEither,hD10,hD11,_hS9,_hS10⟩
  have hAdm := NormalizationBridge.canonical_admissible
    (orbit 196 (t-3)) f W hf
  have hProfiles :=
    ThreeGrowingNineSmallFollowing.three_growing_nine_small_following
      ff a e d W 10 hAdm hA hE (by omega) (by omega)
      hFG hAG hEG (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      hF9 hA9 hE9 hFLow10 hALow10 hELow10 hF10 hD10 hD11
  change
    (ff 11=0 ∨ ff 11=1 ∨ ff 11=9) ∧
    (ff 11=0 →
      a 10=9 ∧ e 10=10 ∧ a 11=9 ∧ e 11=9 ∧
      d 11=backCarry e (W+2) 11 ∧
      backCarry ff W 10=0 ∧ backCarry a (W+1) 10=1 ∧
      backCarry a (W+1) 11=1) ∧
    (ff 11=1 →
      a 10=9 ∧ e 10=10 ∧ a 11=10 ∧ e 11=0 ∧ d 11=1 ∧
      backCarry ff W 10=0 ∧ backCarry a (W+1) 10=1 ∧
      backCarry a (W+1) 11=1) ∧
    (ff 11=9 →
      a 10=10 ∧ e 10=1 ∧ a 11=9 ∧ e 11=0 ∧ d 11=1 ∧
      backCarry ff W 10=1 ∧ backCarry a (W+1) 10=1 ∧
      backCarry a (W+1) 11=0) at hProfiles
  have hRoom13 : 13≤W := by
    apply Classical.byContradiction
    intro hNot
    have hTwelve : W=12 := by omega
    have hF0 : ff 0=18 := by
      exact congrArg (fun xs : List Nat => xs[0]?.getD 0) hPrefix
    have hSym := hAdm.2.2.2.1 0 (by omega)
    change ff 0=ff (W-1-0) at hSym
    have hMirror : W-1-0=11 := by omega
    rw [hMirror] at hSym
    rcases hProfiles.1 with hZero | hOne | hNine <;> omega
  exact ⟨hRoom13,hProfiles⟩

#print axioms actual_high_seventeen_double_zero_next_profiles

theorem actual_high_seventeen_double_zero_third_future_profiles
    (t W : Nat) (f : Nat → Nat) (ht : 3≤t)
    (hf : Canonical (orbit 196 (t-3)) f W) (hRoom : 9≤W)
    (hPrefix : [columnSum f W 0,columnSum f W 1,columnSum f W 2,
      columnSum f W 3,columnSum f W 4,columnSum f W 5,
      columnSum f W 6]=[18,16,13,5,17,6,9])  :
    Palindrome (orbit 196 (t+7)) →
    columnSum f W 7=17 → columnSum f W 8=0 → columnSum f W 9=0 →
    columnSum f W 10=9 → (columnSum f W 11=1 ∨ columnSum f W 11=9) →
let ff := columnSum f W
    let N := W+3
    let a := nextColumns ff W
    let e := nextColumns a (W+1)
    let d := nextColumns e (W+2)
    let u := nextColumns d N
    let r := nextColumns u N
    let q := nextColumns r N
    let s := nextColumns q N
    let v := nextColumns s (N+1)
    13≤W ∧ iterPairs ff W 7=(N+1,s) ∧ Admissible (N+1) s ∧
    carry s (N+1)=0 ∧ carry v (N+1)=0 ∧
    carry (nextColumns v (N+1)) (N+1)=0 ∧
    d 10=9 ∧ d 11=1 ∧ s 9=15 ∧ s 10=16 ∧
    u 11=3 ∧ r 11=7 ∧ q 11=15 ∧ s 11=14 ∧ v 11=9 ∧
    backCarry d N 12=0 ∧ backCarry u N 12=1 ∧ backCarry r N 12=0 ∧
    backCarry s (N+1) 12=0 ∧ backCarry v (N+1) 12=0 ∧
    backCarry s (N+1) 11=1 ∧ backCarry v (N+1) 11=0 ∧
    carry d 12=0 ∧ carry u 12=0 ∧ carry r 12=0 ∧
    carry q 12=1 ∧ carry s 12=1 ∧ carry v 12=1 := by
  intro hPal hF7 hF8 hF9 hF10 hF11
  let ff := columnSum f W
  let N := W+3
  let a := nextColumns ff W
  let e := nextColumns a (W+1)
  let d := nextColumns e (W+2)
  let u := nextColumns d N
  let r := nextColumns u N
  let q := nextColumns r N
  let s := nextColumns q N
  let v := nextColumns s (N+1)
  change 13≤W ∧ iterPairs ff W 7=(N+1,s) ∧ Admissible (N+1) s ∧
    carry s (N+1)=0 ∧ carry v (N+1)=0 ∧
    carry (nextColumns v (N+1)) (N+1)=0 ∧
    d 10=9 ∧ d 11=1 ∧ s 9=15 ∧ s 10=16 ∧
    u 11=3 ∧ r 11=7 ∧ q 11=15 ∧ s 11=14 ∧ v 11=9 ∧
    backCarry d N 12=0 ∧ backCarry u N 12=1 ∧ backCarry r N 12=0 ∧
    backCarry s (N+1) 12=0 ∧ backCarry v (N+1) 12=0 ∧
    backCarry s (N+1) 11=1 ∧ backCarry v (N+1) 11=0 ∧
    carry d 12=0 ∧ carry u 12=0 ∧ carry r 12=0 ∧
    carry q 12=1 ∧ carry s 12=1 ∧ carry v 12=1
  have hNextProfiles := actual_high_seventeen_double_zero_next_profiles
    t W f ht hf hRoom hPrefix hPal hF7 hF8 hF9 hF10
  have hRoom13 : 13≤W := hNextProfiles.1
  have hAdm := NormalizationBridge.canonical_admissible
    (orbit 196 (t-3)) f W hf
  have hPhysical :=
    HighSeventeenZeroForwardGuard.high_seventeen_double_zero_third_future_profiles
      ff W hAdm hRoom13 hPrefix hF7 hF8 hF9 hF10 hF11
  rcases hPhysical with ⟨hSame,hS,hSNg,hVNg,hWNg,hRestrict⟩
  have hSameActual : iterPairs (columnSum f W) W 7=(W+4,s) := by
    simpa only [N,Nat.add_assoc] using hSame
  have hGuards := actual_seven_step_guards t W f s ht hf hSameActual
    hSNg hVNg hWNg hPal
  have hPorts := hRestrict
    (hGuards 7 (by omega)) (hGuards 8 (by omega))
    (hGuards 10 (by omega)) (hGuards 11 (by omega))
  exact ⟨hRoom13,hSame,hS,hSNg,hVNg,hWNg,hPorts⟩

#print axioms actual_high_seventeen_double_zero_third_future_profiles

theorem actual_high_seventeen_double_zero_twelfth_corridor
    (t W : Nat) (f : Nat → Nat) (ht : 3≤t)
    (hf : Canonical (orbit 196 (t-3)) f W) (hRoom : 9≤W)
    (hPrefix : [columnSum f W 0,columnSum f W 1,columnSum f W 2,
      columnSum f W 3,columnSum f W 4,columnSum f W 5,
      columnSum f W 6]=[18,16,13,5,17,6,9])   :
    Palindrome (orbit 196 (t+7)) →
    columnSum f W 7=17 → columnSum f W 8=0 → columnSum f W 9=0 →
    columnSum f W 10=9 → (columnSum f W 11=1 ∨ columnSum f W 11=9) →
let ff := columnSum f W
    let N := W+3
    let a := nextColumns ff W
    let e := nextColumns a (W+1)
    let d := nextColumns e (W+2)
    let u := nextColumns d N
    let r := nextColumns u N
    let q := nextColumns r N
    let s := nextColumns q N
    let v := nextColumns s (N+1)
    13≤W ∧ iterPairs ff W 7=(N+1,s) ∧ Admissible (N+1) s ∧
    carry s (N+1)=0 ∧ carry v (N+1)=0 ∧
    carry (nextColumns v (N+1)) (N+1)=0 ∧
    (d 10=9 ∧ d 11=1 ∧ s 9=15 ∧ s 10=16 ∧
    u 11=3 ∧ r 11=7 ∧ q 11=15 ∧ s 11=14 ∧ v 11=9 ∧
    backCarry d N 12=0 ∧ backCarry u N 12=1 ∧ backCarry r N 12=0 ∧
    backCarry s (N+1) 12=0 ∧ backCarry v (N+1) 12=0 ∧
    backCarry s (N+1) 11=1 ∧ backCarry v (N+1) 11=0 ∧
    carry d 12=0 ∧ carry u 12=0 ∧ carry r 12=0 ∧
    carry q 12=1 ∧ carry s 12=1 ∧ carry v 12=1) ∧
    (4≤d 12 ∧ d 12≤7 ∧ 9≤u 12 ∧ u 12≤14 ∧
    (d 12=4 → u 12=9 ∧ r 12=9 ∧
      backCarry d N 13=1 ∧ backCarry u N 13=1 ∧ backCarry r N 13=0) ∧
    (d 12=7 → u 12=14 ∧ backCarry d N 13=0)) ∧
    (3≤a 12 ∧ a 12≤6 ∧ a 12+1=d 12 ∧
    backCarry a (W+1) 12=0 ∧ carry a 13=0 ∧
    carry ff 13=backCarry ff W 12 ∧
    (ff 11=1 →
      ((2≤ff 12 ∧ ff 12≤5) ∨ (11≤ff 12 ∧ ff 12≤14)) ∧
      ff 12+2=d 12+9*backCarry ff W 12 ∧
      e 12=d 12 ∧ backCarry e (W+2) 12=0 ∧ carry e 13=0) ∧
    (ff 11=9 →
      13≤ff 12 ∧ ff 12≤16 ∧ ff 12=d 12+9 ∧
      e 12=d 12+9 ∧ backCarry ff W 12=1 ∧
      backCarry e (W+2) 12=1 ∧ carry e 13=1)) := by
  intro hPal hF7 hF8 hF9 hF10 hF11
  let ff := columnSum f W
  let N := W+3
  let a := nextColumns ff W
  let e := nextColumns a (W+1)
  let d := nextColumns e (W+2)
  let u := nextColumns d N
  let r := nextColumns u N
  let q := nextColumns r N
  let s := nextColumns q N
  let v := nextColumns s (N+1)
  change 13≤W ∧ iterPairs ff W 7=(N+1,s) ∧ Admissible (N+1) s ∧
    carry s (N+1)=0 ∧ carry v (N+1)=0 ∧
    carry (nextColumns v (N+1)) (N+1)=0 ∧
    (d 10=9 ∧ d 11=1 ∧ s 9=15 ∧ s 10=16 ∧
    u 11=3 ∧ r 11=7 ∧ q 11=15 ∧ s 11=14 ∧ v 11=9 ∧
    backCarry d N 12=0 ∧ backCarry u N 12=1 ∧ backCarry r N 12=0 ∧
    backCarry s (N+1) 12=0 ∧ backCarry v (N+1) 12=0 ∧
    backCarry s (N+1) 11=1 ∧ backCarry v (N+1) 11=0 ∧
    carry d 12=0 ∧ carry u 12=0 ∧ carry r 12=0 ∧
    carry q 12=1 ∧ carry s 12=1 ∧ carry v 12=1) ∧
    (4≤d 12 ∧ d 12≤7 ∧ 9≤u 12 ∧ u 12≤14 ∧
    (d 12=4 → u 12=9 ∧ r 12=9 ∧
      backCarry d N 13=1 ∧ backCarry u N 13=1 ∧ backCarry r N 13=0) ∧
    (d 12=7 → u 12=14 ∧ backCarry d N 13=0)) ∧
    (3≤a 12 ∧ a 12≤6 ∧ a 12+1=d 12 ∧
    backCarry a (W+1) 12=0 ∧ carry a 13=0 ∧
    carry ff 13=backCarry ff W 12 ∧
    (ff 11=1 →
      ((2≤ff 12 ∧ ff 12≤5) ∨ (11≤ff 12 ∧ ff 12≤14)) ∧
      ff 12+2=d 12+9*backCarry ff W 12 ∧
      e 12=d 12 ∧ backCarry e (W+2) 12=0 ∧ carry e 13=0) ∧
    (ff 11=9 →
      13≤ff 12 ∧ ff 12≤16 ∧ ff 12=d 12+9 ∧
      e 12=d 12+9 ∧ backCarry ff W 12=1 ∧
      backCarry e (W+2) 12=1 ∧ carry e 13=1))
  have hNextProfiles := actual_high_seventeen_double_zero_next_profiles
    t W f ht hf hRoom hPrefix hPal hF7 hF8 hF9 hF10
  have hRoom13 : 13≤W := hNextProfiles.1
  have hAdm := NormalizationBridge.canonical_admissible
    (orbit 196 (t-3)) f W hf
  have hPhysical :=
    HighSeventeenZeroForwardGuard.high_seventeen_double_zero_twelfth_corridor
      ff W hAdm hRoom13 hPrefix hF7 hF8 hF9 hF10 hF11
  rcases hPhysical with ⟨hSame,hS,hSNg,hVNg,hWNg,hRestrict⟩
  have hSameActual : iterPairs (columnSum f W) W 7=(W+4,s) := by
    simpa only [N,Nat.add_assoc] using hSame
  have hGuards := actual_seven_step_guards t W f s ht hf hSameActual
    hSNg hVNg hWNg hPal
  have hPorts := hRestrict
    (hGuards 7 (by omega)) (hGuards 8 (by omega))
    (hGuards 10 (by omega)) (hGuards 11 (by omega))
  exact ⟨hRoom13,hSame,hS,hSNg,hVNg,hWNg,hPorts⟩

#print axioms actual_high_seventeen_double_zero_twelfth_corridor

theorem actual_high_seventeen_double_zero_twelfth_nine_profiles
    (t W : Nat) (f : Nat → Nat) (ht : 3≤t)
    (hf : Canonical (orbit 196 (t-3)) f W) (hRoom : 9≤W)
    (hPrefix : [columnSum f W 0,columnSum f W 1,columnSum f W 2,
      columnSum f W 3,columnSum f W 4,columnSum f W 5,
      columnSum f W 6]=[18,16,13,5,17,6,9])    :
    Palindrome (orbit 196 (t+7)) →
    columnSum f W 7=17 → columnSum f W 8=0 → columnSum f W 9=0 →
    columnSum f W 10=9 → (columnSum f W 11=1 ∨ columnSum f W 11=9) →
let ff := columnSum f W
    let N := W+3
    let a := nextColumns ff W
    let e := nextColumns a (W+1)
    let d := nextColumns e (W+2)
    let u := nextColumns d N
    let r := nextColumns u N
    let q := nextColumns r N
    let s := nextColumns q N
    let v := nextColumns s (N+1)
    14≤W ∧ iterPairs ff W 7=(N+1,s) ∧ Admissible (N+1) s ∧
    carry s (N+1)=0 ∧ carry v (N+1)=0 ∧
    carry (nextColumns v (N+1)) (N+1)=0 ∧
    ((d 10=9 ∧ d 11=1 ∧ s 9=15 ∧ s 10=16 ∧
     u 11=3 ∧ r 11=7 ∧ q 11=15 ∧ s 11=14 ∧ v 11=9 ∧
    backCarry d N 12=0 ∧ backCarry u N 12=1 ∧ backCarry r N 12=0 ∧
    backCarry s (N+1) 12=0 ∧ backCarry v (N+1) 12=0 ∧
    backCarry s (N+1) 11=1 ∧ backCarry v (N+1) 11=0 ∧
    carry d 12=0 ∧ carry u 12=0 ∧ carry r 12=0 ∧
    carry q 12=1 ∧ carry s 12=1 ∧ carry v 12=1) ∧
     (4≤d 12 ∧ d 12≤7 ∧ 9≤u 12 ∧ u 12≤14 ∧
    (d 12=4 → u 12=9 ∧ r 12=9 ∧
      backCarry d N 13=1 ∧ backCarry u N 13=1 ∧ backCarry r N 13=0) ∧
    (d 12=7 → u 12=14 ∧ backCarry d N 13=0)) ∧
     (3≤a 12 ∧ a 12≤6 ∧ a 12+1=d 12 ∧
    backCarry a (W+1) 12=0 ∧ carry a 13=0 ∧
    carry ff 13=backCarry ff W 12 ∧
    (ff 11=1 →
      ((2≤ff 12 ∧ ff 12≤5) ∨ (11≤ff 12 ∧ ff 12≤14)) ∧
      ff 12+2=d 12+9*backCarry ff W 12 ∧
      e 12=d 12 ∧ backCarry e (W+2) 12=0 ∧ carry e 13=0) ∧
    (ff 11=9 →
      13≤ff 12 ∧ ff 12≤16 ∧ ff 12=d 12+9 ∧
      e 12=d 12+9 ∧ backCarry ff W 12=1 ∧
      backCarry e (W+2) 12=1 ∧ carry e 13=1))) ∧
    (s 12=9 ∧ v 12=9 ∧
    backCarry s (N+1) 13=0 ∧ backCarry v (N+1) 13=0 ∧
    carry d 13=0 ∧ carry u 13=1 ∧ carry r 13=0 ∧
    carry s 13=1 ∧ carry v 13=1 ∧
    ((d 12=5 ∧ u 12=10 ∧ r 12=1 ∧ q 12=3 ∧
      backCarry d N 13=0 ∧ backCarry u N 13=1 ∧ backCarry r N 13=1 ∧
      backCarry q N 12=0 ∧ carry q 13=0) ∨
     (d 12=6 ∧ u 12=13 ∧ r 12=6 ∧ q 12=12 ∧
      backCarry d N 13=1 ∧ backCarry u N 13=0 ∧ backCarry r N 13=0 ∧
      backCarry q N 12=1 ∧ carry q 13=1))) ∧
    (ff 11=1 → ff 12=3 ∨ ff 12=4 ∨ ff 12=12 ∨ ff 12=13) ∧
     (ff 11=9 → ff 12=14 ∨ ff 12=15) := by
  intro hPal hF7 hF8 hF9 hF10 hF11
  let ff := columnSum f W
  let N := W+3
  let a := nextColumns ff W
  let e := nextColumns a (W+1)
  let d := nextColumns e (W+2)
  let u := nextColumns d N
  let r := nextColumns u N
  let q := nextColumns r N
  let s := nextColumns q N
  let v := nextColumns s (N+1)
  change 14≤W ∧ iterPairs ff W 7=(N+1,s) ∧ Admissible (N+1) s ∧
    carry s (N+1)=0 ∧ carry v (N+1)=0 ∧
    carry (nextColumns v (N+1)) (N+1)=0 ∧
    ((d 10=9 ∧ d 11=1 ∧ s 9=15 ∧ s 10=16 ∧
     u 11=3 ∧ r 11=7 ∧ q 11=15 ∧ s 11=14 ∧ v 11=9 ∧
    backCarry d N 12=0 ∧ backCarry u N 12=1 ∧ backCarry r N 12=0 ∧
    backCarry s (N+1) 12=0 ∧ backCarry v (N+1) 12=0 ∧
    backCarry s (N+1) 11=1 ∧ backCarry v (N+1) 11=0 ∧
    carry d 12=0 ∧ carry u 12=0 ∧ carry r 12=0 ∧
    carry q 12=1 ∧ carry s 12=1 ∧ carry v 12=1) ∧
     (4≤d 12 ∧ d 12≤7 ∧ 9≤u 12 ∧ u 12≤14 ∧
    (d 12=4 → u 12=9 ∧ r 12=9 ∧
      backCarry d N 13=1 ∧ backCarry u N 13=1 ∧ backCarry r N 13=0) ∧
    (d 12=7 → u 12=14 ∧ backCarry d N 13=0)) ∧
     (3≤a 12 ∧ a 12≤6 ∧ a 12+1=d 12 ∧
    backCarry a (W+1) 12=0 ∧ carry a 13=0 ∧
    carry ff 13=backCarry ff W 12 ∧
    (ff 11=1 →
      ((2≤ff 12 ∧ ff 12≤5) ∨ (11≤ff 12 ∧ ff 12≤14)) ∧
      ff 12+2=d 12+9*backCarry ff W 12 ∧
      e 12=d 12 ∧ backCarry e (W+2) 12=0 ∧ carry e 13=0) ∧
    (ff 11=9 →
      13≤ff 12 ∧ ff 12≤16 ∧ ff 12=d 12+9 ∧
      e 12=d 12+9 ∧ backCarry ff W 12=1 ∧
      backCarry e (W+2) 12=1 ∧ carry e 13=1))) ∧
    (s 12=9 ∧ v 12=9 ∧
    backCarry s (N+1) 13=0 ∧ backCarry v (N+1) 13=0 ∧
    carry d 13=0 ∧ carry u 13=1 ∧ carry r 13=0 ∧
    carry s 13=1 ∧ carry v 13=1 ∧
    ((d 12=5 ∧ u 12=10 ∧ r 12=1 ∧ q 12=3 ∧
      backCarry d N 13=0 ∧ backCarry u N 13=1 ∧ backCarry r N 13=1 ∧
      backCarry q N 12=0 ∧ carry q 13=0) ∨
     (d 12=6 ∧ u 12=13 ∧ r 12=6 ∧ q 12=12 ∧
      backCarry d N 13=1 ∧ backCarry u N 13=0 ∧ backCarry r N 13=0 ∧
      backCarry q N 12=1 ∧ carry q 13=1))) ∧
    (ff 11=1 → ff 12=3 ∨ ff 12=4 ∨ ff 12=12 ∨ ff 12=13) ∧
     (ff 11=9 → ff 12=14 ∨ ff 12=15)
  have hNextProfiles := actual_high_seventeen_double_zero_next_profiles
    t W f ht hf hRoom hPrefix hPal hF7 hF8 hF9 hF10
  have hRoom13 : 13≤W := hNextProfiles.1
  have hAdm := NormalizationBridge.canonical_admissible
    (orbit 196 (t-3)) f W hf
  have hPhysical :=
    HighSeventeenZeroForwardGuard.high_seventeen_double_zero_twelfth_nine_profiles
      ff W hAdm hRoom13 hPrefix hF7 hF8 hF9 hF10 hF11
  rcases hPhysical with ⟨hSame,hS,hSNg,hVNg,hWNg,hRestrict⟩
  have hSameActual : iterPairs (columnSum f W) W 7=(W+4,s) := by
    simpa only [N,Nat.add_assoc] using hSame
  have hGuards := actual_seven_step_guards t W f s ht hf hSameActual
    hSNg hVNg hWNg hPal
  have hPorts := hRestrict
    (hGuards 7 (by omega)) (hGuards 8 (by omega))
    (hGuards 10 (by omega)) (hGuards 11 (by omega))
  exact ⟨hPorts.1,hSame,hS,hSNg,hVNg,hWNg,hPorts.2⟩

#print axioms actual_high_seventeen_double_zero_twelfth_nine_profiles

theorem actual_high_seventeen_double_zero_thirteenth_nine_corridor
    (t W : Nat) (f : Nat → Nat) (ht : 3≤t)
    (hf : Canonical (orbit 196 (t-3)) f W) (hRoom : 9≤W)
    (hPrefix : [columnSum f W 0,columnSum f W 1,columnSum f W 2,
      columnSum f W 3,columnSum f W 4,columnSum f W 5,
      columnSum f W 6]=[18,16,13,5,17,6,9]) :
    Palindrome (orbit 196 (t+7)) →
    columnSum f W 7=17 → columnSum f W 8=0 → columnSum f W 9=0 →
    columnSum f W 10=9 → columnSum f W 11=9 →
let ff := columnSum f W
    let N := W+3
    let a := nextColumns ff W
    let e := nextColumns a (W+1)
    let d := nextColumns e (W+2)
    let u := nextColumns d N
    let r := nextColumns u N
    let q := nextColumns r N
    let s := nextColumns q N
    let v := nextColumns s (N+1)
    14≤W ∧ iterPairs ff W 7=(N+1,s) ∧ Admissible (N+1) s ∧
    carry s (N+1)=0 ∧ carry v (N+1)=0 ∧
    carry (nextColumns v (N+1)) (N+1)=0 ∧
    (14≤W ∧ ((d 10=9 ∧ d 11=1 ∧ s 9=15 ∧ s 10=16 ∧
     u 11=3 ∧ r 11=7 ∧ q 11=15 ∧ s 11=14 ∧ v 11=9 ∧
    backCarry d N 12=0 ∧ backCarry u N 12=1 ∧ backCarry r N 12=0 ∧
    backCarry s (N+1) 12=0 ∧ backCarry v (N+1) 12=0 ∧
    backCarry s (N+1) 11=1 ∧ backCarry v (N+1) 11=0 ∧
    carry d 12=0 ∧ carry u 12=0 ∧ carry r 12=0 ∧
    carry q 12=1 ∧ carry s 12=1 ∧ carry v 12=1) ∧
     (4≤d 12 ∧ d 12≤7 ∧ 9≤u 12 ∧ u 12≤14 ∧
    (d 12=4 → u 12=9 ∧ r 12=9 ∧
      backCarry d N 13=1 ∧ backCarry u N 13=1 ∧ backCarry r N 13=0) ∧
    (d 12=7 → u 12=14 ∧ backCarry d N 13=0)) ∧
     (3≤a 12 ∧ a 12≤6 ∧ a 12+1=d 12 ∧
    backCarry a (W+1) 12=0 ∧ carry a 13=0 ∧
    carry ff 13=backCarry ff W 12 ∧
    (ff 11=1 →
      ((2≤ff 12 ∧ ff 12≤5) ∨ (11≤ff 12 ∧ ff 12≤14)) ∧
      ff 12+2=d 12+9*backCarry ff W 12 ∧
      e 12=d 12 ∧ backCarry e (W+2) 12=0 ∧ carry e 13=0) ∧
    (ff 11=9 →
      13≤ff 12 ∧ ff 12≤16 ∧ ff 12=d 12+9 ∧
      e 12=d 12+9 ∧ backCarry ff W 12=1 ∧
      backCarry e (W+2) 12=1 ∧ carry e 13=1))) ∧
     (s 12=9 ∧ v 12=9 ∧
    backCarry s (N+1) 13=0 ∧ backCarry v (N+1) 13=0 ∧
    carry d 13=0 ∧ carry u 13=1 ∧ carry r 13=0 ∧
    carry s 13=1 ∧ carry v 13=1 ∧
    ((d 12=5 ∧ u 12=10 ∧ r 12=1 ∧ q 12=3 ∧
      backCarry d N 13=0 ∧ backCarry u N 13=1 ∧ backCarry r N 13=1 ∧
      backCarry q N 12=0 ∧ carry q 13=0) ∨
     (d 12=6 ∧ u 12=13 ∧ r 12=6 ∧ q 12=12 ∧
      backCarry d N 13=1 ∧ backCarry u N 13=0 ∧ backCarry r N 13=0 ∧
      backCarry q N 12=1 ∧ carry q 13=1))) ∧
     (ff 11=1 → ff 12=3 ∨ ff 12=4 ∨ ff 12=12 ∨ ff 12=13) ∧
     (ff 11=9 → ff 12=14 ∨ ff 12=15)) ∧
    (v 13=9 ∧ (s 13=4 ∨ s 13=9) ∧
    backCarry s (N+1) 14=0 ∧ backCarry v (N+1) 14=0 ∧
    carry v 14=1 ∧
    (q 12=3 → 7≤d 13 ∧ d 13≤9 ∧
      ((d 13=7 ∧ u 13=14 ∧ r 13=10 ∧ q 13=1 ∧ s 13=4 ∧ backCarry d N 14=0 ∧ backCarry u N 14=1 ∧ backCarry r N 14=1 ∧ backCarry q N 13=0 ∧ carry d 14=0 ∧ carry u 14=1 ∧ carry r 14=1 ∧ carry q 14=0 ∧ carry s 14=0) ∨
       (d 13=8 ∧ u 13=16 ∧ r 13=13 ∧ q 13=6 ∧ s 13=9 ∧ backCarry d N 14=0 ∧ backCarry u N 14=0 ∧ backCarry r N 14=0 ∧ backCarry q N 13=0 ∧ carry d 14=0 ∧ carry u 14=1 ∧ carry r 14=1 ∧ carry q 14=0 ∧ carry s 14=1) ∨
       (d 13=8 ∧ u 13=17 ∧ r 13=15 ∧ q 13=10 ∧ s 13=4 ∧ backCarry d N 14=1 ∧ backCarry u N 14=0 ∧ backCarry r N 14=0 ∧ backCarry q N 13=1 ∧ carry d 14=0 ∧ carry u 14=1 ∧ carry r 14=1 ∧ carry q 14=1 ∧ carry s 14=0) ∨
       (d 13=9 ∧ u 13=18 ∧ r 13=17 ∧ q 13=15 ∧ s 13=9 ∧ backCarry d N 14=0 ∧ backCarry u N 14=0 ∧ backCarry r N 14=1 ∧ backCarry q N 13=1 ∧ carry d 14=0 ∧ carry u 14=1 ∧ carry r 14=1 ∧ carry q 14=1 ∧ carry s 14=1))) ∧
    (q 12=12 → 10≤d 13 ∧ d 13≤11 ∧
      ((d 13=10 ∧ u 13=1 ∧ r 13=3 ∧ q 13=6 ∧ s 13=9 ∧ backCarry d N 14=1 ∧ backCarry u N 14=0 ∧ backCarry r N 14=0 ∧ backCarry q N 13=0 ∧ carry d 14=1 ∧ carry u 14=0 ∧ carry r 14=0 ∧ carry q 14=0 ∧ carry s 14=1) ∨
       (d 13=11 ∧ u 13=2 ∧ r 13=5 ∧ q 13=10 ∧ s 13=4 ∧ backCarry d N 14=0 ∧ backCarry u N 14=0 ∧ backCarry r N 14=0 ∧ backCarry q N 13=1 ∧ carry d 14=1 ∧ carry u 14=0 ∧ carry r 14=0 ∧ carry q 14=1 ∧ carry s 14=0) ∨
       (d 13=11 ∧ u 13=3 ∧ r 13=7 ∧ q 13=15 ∧ s 13=9 ∧ backCarry d N 14=1 ∧ backCarry u N 14=0 ∧ backCarry r N 14=1 ∧ backCarry q N 13=1 ∧ carry d 14=1 ∧ carry u 14=0 ∧ carry r 14=0 ∧ carry q 14=1 ∧ carry s 14=1)))) ∧
    (7≤a 13 ∧ a 13≤9 ∧ 11≤e 13 ∧ e 13≤14 ∧
    backCarry a (W+1) 13=0 ∧ backCarry e (W+2) 13=1 ∧
    carry a 14=0 ∧ carry e 14=1 ∧
    carry ff 14=backCarry ff W 13 ∧
    (ff 12=14 →
      (ff 13=2 ∨ ff 13=3 ∨ ff 13=4 ∨
       ff 13=11 ∨ ff 13=12 ∨ ff 13=13) ∧
      a 13=d 13 ∧ e 13=d 13+4 ∧
      ff 13+5=d 13+9*backCarry ff W 13) ∧
    (ff 12=15 →
      (ff 13=2 ∨ ff 13=3 ∨ ff 13=11 ∨ ff 13=12) ∧
      a 13+2=d 13 ∧ e 13=d 13+3 ∧
      ff 13+8=d 13+9*backCarry ff W 13)) := by
  intro hPal hF7 hF8 hF9 hF10 hF11
  let ff := columnSum f W
  let N := W+3
  let a := nextColumns ff W
  let e := nextColumns a (W+1)
  let d := nextColumns e (W+2)
  let u := nextColumns d N
  let r := nextColumns u N
  let q := nextColumns r N
  let s := nextColumns q N
  let v := nextColumns s (N+1)
  change 14≤W ∧ iterPairs ff W 7=(N+1,s) ∧ Admissible (N+1) s ∧
    carry s (N+1)=0 ∧ carry v (N+1)=0 ∧
    carry (nextColumns v (N+1)) (N+1)=0 ∧
    (14≤W ∧ ((d 10=9 ∧ d 11=1 ∧ s 9=15 ∧ s 10=16 ∧
     u 11=3 ∧ r 11=7 ∧ q 11=15 ∧ s 11=14 ∧ v 11=9 ∧
    backCarry d N 12=0 ∧ backCarry u N 12=1 ∧ backCarry r N 12=0 ∧
    backCarry s (N+1) 12=0 ∧ backCarry v (N+1) 12=0 ∧
    backCarry s (N+1) 11=1 ∧ backCarry v (N+1) 11=0 ∧
    carry d 12=0 ∧ carry u 12=0 ∧ carry r 12=0 ∧
    carry q 12=1 ∧ carry s 12=1 ∧ carry v 12=1) ∧
     (4≤d 12 ∧ d 12≤7 ∧ 9≤u 12 ∧ u 12≤14 ∧
    (d 12=4 → u 12=9 ∧ r 12=9 ∧
      backCarry d N 13=1 ∧ backCarry u N 13=1 ∧ backCarry r N 13=0) ∧
    (d 12=7 → u 12=14 ∧ backCarry d N 13=0)) ∧
     (3≤a 12 ∧ a 12≤6 ∧ a 12+1=d 12 ∧
    backCarry a (W+1) 12=0 ∧ carry a 13=0 ∧
    carry ff 13=backCarry ff W 12 ∧
    (ff 11=1 →
      ((2≤ff 12 ∧ ff 12≤5) ∨ (11≤ff 12 ∧ ff 12≤14)) ∧
      ff 12+2=d 12+9*backCarry ff W 12 ∧
      e 12=d 12 ∧ backCarry e (W+2) 12=0 ∧ carry e 13=0) ∧
    (ff 11=9 →
      13≤ff 12 ∧ ff 12≤16 ∧ ff 12=d 12+9 ∧
      e 12=d 12+9 ∧ backCarry ff W 12=1 ∧
      backCarry e (W+2) 12=1 ∧ carry e 13=1))) ∧
     (s 12=9 ∧ v 12=9 ∧
    backCarry s (N+1) 13=0 ∧ backCarry v (N+1) 13=0 ∧
    carry d 13=0 ∧ carry u 13=1 ∧ carry r 13=0 ∧
    carry s 13=1 ∧ carry v 13=1 ∧
    ((d 12=5 ∧ u 12=10 ∧ r 12=1 ∧ q 12=3 ∧
      backCarry d N 13=0 ∧ backCarry u N 13=1 ∧ backCarry r N 13=1 ∧
      backCarry q N 12=0 ∧ carry q 13=0) ∨
     (d 12=6 ∧ u 12=13 ∧ r 12=6 ∧ q 12=12 ∧
      backCarry d N 13=1 ∧ backCarry u N 13=0 ∧ backCarry r N 13=0 ∧
      backCarry q N 12=1 ∧ carry q 13=1))) ∧
     (ff 11=1 → ff 12=3 ∨ ff 12=4 ∨ ff 12=12 ∨ ff 12=13) ∧
     (ff 11=9 → ff 12=14 ∨ ff 12=15)) ∧
    (v 13=9 ∧ (s 13=4 ∨ s 13=9) ∧
    backCarry s (N+1) 14=0 ∧ backCarry v (N+1) 14=0 ∧
    carry v 14=1 ∧
    (q 12=3 → 7≤d 13 ∧ d 13≤9 ∧
      ((d 13=7 ∧ u 13=14 ∧ r 13=10 ∧ q 13=1 ∧ s 13=4 ∧ backCarry d N 14=0 ∧ backCarry u N 14=1 ∧ backCarry r N 14=1 ∧ backCarry q N 13=0 ∧ carry d 14=0 ∧ carry u 14=1 ∧ carry r 14=1 ∧ carry q 14=0 ∧ carry s 14=0) ∨
       (d 13=8 ∧ u 13=16 ∧ r 13=13 ∧ q 13=6 ∧ s 13=9 ∧ backCarry d N 14=0 ∧ backCarry u N 14=0 ∧ backCarry r N 14=0 ∧ backCarry q N 13=0 ∧ carry d 14=0 ∧ carry u 14=1 ∧ carry r 14=1 ∧ carry q 14=0 ∧ carry s 14=1) ∨
       (d 13=8 ∧ u 13=17 ∧ r 13=15 ∧ q 13=10 ∧ s 13=4 ∧ backCarry d N 14=1 ∧ backCarry u N 14=0 ∧ backCarry r N 14=0 ∧ backCarry q N 13=1 ∧ carry d 14=0 ∧ carry u 14=1 ∧ carry r 14=1 ∧ carry q 14=1 ∧ carry s 14=0) ∨
       (d 13=9 ∧ u 13=18 ∧ r 13=17 ∧ q 13=15 ∧ s 13=9 ∧ backCarry d N 14=0 ∧ backCarry u N 14=0 ∧ backCarry r N 14=1 ∧ backCarry q N 13=1 ∧ carry d 14=0 ∧ carry u 14=1 ∧ carry r 14=1 ∧ carry q 14=1 ∧ carry s 14=1))) ∧
    (q 12=12 → 10≤d 13 ∧ d 13≤11 ∧
      ((d 13=10 ∧ u 13=1 ∧ r 13=3 ∧ q 13=6 ∧ s 13=9 ∧ backCarry d N 14=1 ∧ backCarry u N 14=0 ∧ backCarry r N 14=0 ∧ backCarry q N 13=0 ∧ carry d 14=1 ∧ carry u 14=0 ∧ carry r 14=0 ∧ carry q 14=0 ∧ carry s 14=1) ∨
       (d 13=11 ∧ u 13=2 ∧ r 13=5 ∧ q 13=10 ∧ s 13=4 ∧ backCarry d N 14=0 ∧ backCarry u N 14=0 ∧ backCarry r N 14=0 ∧ backCarry q N 13=1 ∧ carry d 14=1 ∧ carry u 14=0 ∧ carry r 14=0 ∧ carry q 14=1 ∧ carry s 14=0) ∨
       (d 13=11 ∧ u 13=3 ∧ r 13=7 ∧ q 13=15 ∧ s 13=9 ∧ backCarry d N 14=1 ∧ backCarry u N 14=0 ∧ backCarry r N 14=1 ∧ backCarry q N 13=1 ∧ carry d 14=1 ∧ carry u 14=0 ∧ carry r 14=0 ∧ carry q 14=1 ∧ carry s 14=1)))) ∧
    (7≤a 13 ∧ a 13≤9 ∧ 11≤e 13 ∧ e 13≤14 ∧
    backCarry a (W+1) 13=0 ∧ backCarry e (W+2) 13=1 ∧
    carry a 14=0 ∧ carry e 14=1 ∧
    carry ff 14=backCarry ff W 13 ∧
    (ff 12=14 →
      (ff 13=2 ∨ ff 13=3 ∨ ff 13=4 ∨
       ff 13=11 ∨ ff 13=12 ∨ ff 13=13) ∧
      a 13=d 13 ∧ e 13=d 13+4 ∧
      ff 13+5=d 13+9*backCarry ff W 13) ∧
    (ff 12=15 →
      (ff 13=2 ∨ ff 13=3 ∨ ff 13=11 ∨ ff 13=12) ∧
      a 13+2=d 13 ∧ e 13=d 13+3 ∧
      ff 13+8=d 13+9*backCarry ff W 13))
  have hPrevious := actual_high_seventeen_double_zero_twelfth_nine_profiles
    t W f ht hf hRoom hPrefix hPal hF7 hF8 hF9 hF10 (Or.inr hF11)
  have hRoom14 : 14≤W := hPrevious.1
  have hAdm := NormalizationBridge.canonical_admissible
    (orbit 196 (t-3)) f W hf
  have hPhysical :=
    HighSeventeenZeroForwardGuard.high_seventeen_double_zero_thirteenth_nine_corridor
      ff W hAdm (by omega) hPrefix hF7 hF8 hF9 hF10 hF11
  rcases hPhysical with ⟨hSame,hS,hSNg,hVNg,hWNg,hRestrict⟩
  have hSameActual : iterPairs (columnSum f W) W 7=(W+4,s) := by
    simpa only [N,Nat.add_assoc] using hSame
  have hGuards := actual_seven_step_guards t W f s ht hf hSameActual
    hSNg hVNg hWNg hPal
  have hPorts := hRestrict
    (hGuards 7 (by omega)) (hGuards 8 (by omega))
    (hGuards 10 (by omega)) (hGuards 11 (by omega))
    (hGuards 13 (by omega))
  exact ⟨hRoom14,hSame,hS,hSNg,hVNg,hWNg,hPorts⟩

#print axioms actual_high_seventeen_double_zero_thirteenth_nine_corridor

theorem actual_high_seventeen_double_zero_thirteenth_one_corridor
    (t W : Nat) (f : Nat → Nat) (ht : 3≤t)
    (hf : Canonical (orbit 196 (t-3)) f W) (hRoom : 9≤W)
    (hPrefix : [columnSum f W 0,columnSum f W 1,columnSum f W 2,
      columnSum f W 3,columnSum f W 4,columnSum f W 5,
      columnSum f W 6]=[18,16,13,5,17,6,9]) :
    Palindrome (orbit 196 (t+7)) →
    columnSum f W 7=17 → columnSum f W 8=0 → columnSum f W 9=0 →
    columnSum f W 10=9 → columnSum f W 11=1 →
let ff := columnSum f W
    let N := W+3
    let a := nextColumns ff W
    let e := nextColumns a (W+1)
    let d := nextColumns e (W+2)
    let u := nextColumns d N
    let r := nextColumns u N
    let q := nextColumns r N
    let s := nextColumns q N
    let v := nextColumns s (N+1)
    14≤W ∧ iterPairs ff W 7=(N+1,s) ∧ Admissible (N+1) s ∧
    carry s (N+1)=0 ∧ carry v (N+1)=0 ∧
    carry (nextColumns v (N+1)) (N+1)=0 ∧
    (14≤W ∧ ((d 10=9 ∧ d 11=1 ∧ s 9=15 ∧ s 10=16 ∧
     u 11=3 ∧ r 11=7 ∧ q 11=15 ∧ s 11=14 ∧ v 11=9 ∧
    backCarry d N 12=0 ∧ backCarry u N 12=1 ∧ backCarry r N 12=0 ∧
    backCarry s (N+1) 12=0 ∧ backCarry v (N+1) 12=0 ∧
    backCarry s (N+1) 11=1 ∧ backCarry v (N+1) 11=0 ∧
    carry d 12=0 ∧ carry u 12=0 ∧ carry r 12=0 ∧
    carry q 12=1 ∧ carry s 12=1 ∧ carry v 12=1) ∧
     (4≤d 12 ∧ d 12≤7 ∧ 9≤u 12 ∧ u 12≤14 ∧
    (d 12=4 → u 12=9 ∧ r 12=9 ∧
      backCarry d N 13=1 ∧ backCarry u N 13=1 ∧ backCarry r N 13=0) ∧
    (d 12=7 → u 12=14 ∧ backCarry d N 13=0)) ∧
     (3≤a 12 ∧ a 12≤6 ∧ a 12+1=d 12 ∧
    backCarry a (W+1) 12=0 ∧ carry a 13=0 ∧
    carry ff 13=backCarry ff W 12 ∧
    (ff 11=1 →
      ((2≤ff 12 ∧ ff 12≤5) ∨ (11≤ff 12 ∧ ff 12≤14)) ∧
      ff 12+2=d 12+9*backCarry ff W 12 ∧
      e 12=d 12 ∧ backCarry e (W+2) 12=0 ∧ carry e 13=0) ∧
    (ff 11=9 →
      13≤ff 12 ∧ ff 12≤16 ∧ ff 12=d 12+9 ∧
      e 12=d 12+9 ∧ backCarry ff W 12=1 ∧
      backCarry e (W+2) 12=1 ∧ carry e 13=1))) ∧
     (s 12=9 ∧ v 12=9 ∧
    backCarry s (N+1) 13=0 ∧ backCarry v (N+1) 13=0 ∧
    carry d 13=0 ∧ carry u 13=1 ∧ carry r 13=0 ∧
    carry s 13=1 ∧ carry v 13=1 ∧
    ((d 12=5 ∧ u 12=10 ∧ r 12=1 ∧ q 12=3 ∧
      backCarry d N 13=0 ∧ backCarry u N 13=1 ∧ backCarry r N 13=1 ∧
      backCarry q N 12=0 ∧ carry q 13=0) ∨
     (d 12=6 ∧ u 12=13 ∧ r 12=6 ∧ q 12=12 ∧
      backCarry d N 13=1 ∧ backCarry u N 13=0 ∧ backCarry r N 13=0 ∧
      backCarry q N 12=1 ∧ carry q 13=1))) ∧
     (ff 11=1 → ff 12=3 ∨ ff 12=4 ∨ ff 12=12 ∨ ff 12=13) ∧
     (ff 11=9 → ff 12=14 ∨ ff 12=15)) ∧
    (v 13=9 ∧ (s 13=4 ∨ s 13=9) ∧
    backCarry s (N+1) 14=0 ∧ backCarry v (N+1) 14=0 ∧
    carry v 14=1 ∧
    (q 12=3 → 7≤d 13 ∧ d 13≤9 ∧
      ((d 13=7 ∧ u 13=14 ∧ r 13=10 ∧ q 13=1 ∧ s 13=4 ∧ backCarry d N 14=0 ∧ backCarry u N 14=1 ∧ backCarry r N 14=1 ∧ backCarry q N 13=0 ∧ carry d 14=0 ∧ carry u 14=1 ∧ carry r 14=1 ∧ carry q 14=0 ∧ carry s 14=0) ∨
       (d 13=8 ∧ u 13=16 ∧ r 13=13 ∧ q 13=6 ∧ s 13=9 ∧ backCarry d N 14=0 ∧ backCarry u N 14=0 ∧ backCarry r N 14=0 ∧ backCarry q N 13=0 ∧ carry d 14=0 ∧ carry u 14=1 ∧ carry r 14=1 ∧ carry q 14=0 ∧ carry s 14=1) ∨
       (d 13=8 ∧ u 13=17 ∧ r 13=15 ∧ q 13=10 ∧ s 13=4 ∧ backCarry d N 14=1 ∧ backCarry u N 14=0 ∧ backCarry r N 14=0 ∧ backCarry q N 13=1 ∧ carry d 14=0 ∧ carry u 14=1 ∧ carry r 14=1 ∧ carry q 14=1 ∧ carry s 14=0) ∨
       (d 13=9 ∧ u 13=18 ∧ r 13=17 ∧ q 13=15 ∧ s 13=9 ∧ backCarry d N 14=0 ∧ backCarry u N 14=0 ∧ backCarry r N 14=1 ∧ backCarry q N 13=1 ∧ carry d 14=0 ∧ carry u 14=1 ∧ carry r 14=1 ∧ carry q 14=1 ∧ carry s 14=1))) ∧
    (q 12=12 → 10≤d 13 ∧ d 13≤11 ∧
      ((d 13=10 ∧ u 13=1 ∧ r 13=3 ∧ q 13=6 ∧ s 13=9 ∧ backCarry d N 14=1 ∧ backCarry u N 14=0 ∧ backCarry r N 14=0 ∧ backCarry q N 13=0 ∧ carry d 14=1 ∧ carry u 14=0 ∧ carry r 14=0 ∧ carry q 14=0 ∧ carry s 14=1) ∨
       (d 13=11 ∧ u 13=2 ∧ r 13=5 ∧ q 13=10 ∧ s 13=4 ∧ backCarry d N 14=0 ∧ backCarry u N 14=0 ∧ backCarry r N 14=0 ∧ backCarry q N 13=1 ∧ carry d 14=1 ∧ carry u 14=0 ∧ carry r 14=0 ∧ carry q 14=1 ∧ carry s 14=0) ∨
       (d 13=11 ∧ u 13=3 ∧ r 13=7 ∧ q 13=15 ∧ s 13=9 ∧ backCarry d N 14=1 ∧ backCarry u N 14=0 ∧ backCarry r N 14=1 ∧ backCarry q N 13=1 ∧ carry d 14=1 ∧ carry u 14=0 ∧ carry r 14=0 ∧ carry q 14=1 ∧ carry s 14=1)))) ∧
    (7≤a 13 ∧ a 13≤9 ∧ 11≤e 13 ∧ e 13≤14 ∧
    backCarry a (W+1) 13=0 ∧ backCarry e (W+2) 13=1 ∧
    carry a 14=0 ∧ carry e 14=1 ∧
    carry ff 14=backCarry ff W 13 ∧
    ((ff 12=3 ∨ ff 12=12) →
      (ff 13=4 ∨ ff 13=5 ∨ ff 13=6 ∨
       ff 13=13 ∨ ff 13=14 ∨ ff 13=15) ∧
      a 13=d 13 ∧ e 13=d 13+4 ∧
      ff 13+3=d 13+9*backCarry ff W 13) ∧
    ((ff 12=4 ∨ ff 12=13) →
      (ff 13=4 ∨ ff 13=5 ∨ ff 13=13 ∨ ff 13=14) ∧
      a 13+2=d 13 ∧ e 13=d 13+3 ∧
      ff 13+6=d 13+9*backCarry ff W 13)) := by
  intro hPal hF7 hF8 hF9 hF10 hF11
  let ff := columnSum f W
  let N := W+3
  let a := nextColumns ff W
  let e := nextColumns a (W+1)
  let d := nextColumns e (W+2)
  let u := nextColumns d N
  let r := nextColumns u N
  let q := nextColumns r N
  let s := nextColumns q N
  let v := nextColumns s (N+1)
  change 14≤W ∧ iterPairs ff W 7=(N+1,s) ∧ Admissible (N+1) s ∧
    carry s (N+1)=0 ∧ carry v (N+1)=0 ∧
    carry (nextColumns v (N+1)) (N+1)=0 ∧
    (14≤W ∧ ((d 10=9 ∧ d 11=1 ∧ s 9=15 ∧ s 10=16 ∧
     u 11=3 ∧ r 11=7 ∧ q 11=15 ∧ s 11=14 ∧ v 11=9 ∧
    backCarry d N 12=0 ∧ backCarry u N 12=1 ∧ backCarry r N 12=0 ∧
    backCarry s (N+1) 12=0 ∧ backCarry v (N+1) 12=0 ∧
    backCarry s (N+1) 11=1 ∧ backCarry v (N+1) 11=0 ∧
    carry d 12=0 ∧ carry u 12=0 ∧ carry r 12=0 ∧
    carry q 12=1 ∧ carry s 12=1 ∧ carry v 12=1) ∧
     (4≤d 12 ∧ d 12≤7 ∧ 9≤u 12 ∧ u 12≤14 ∧
    (d 12=4 → u 12=9 ∧ r 12=9 ∧
      backCarry d N 13=1 ∧ backCarry u N 13=1 ∧ backCarry r N 13=0) ∧
    (d 12=7 → u 12=14 ∧ backCarry d N 13=0)) ∧
     (3≤a 12 ∧ a 12≤6 ∧ a 12+1=d 12 ∧
    backCarry a (W+1) 12=0 ∧ carry a 13=0 ∧
    carry ff 13=backCarry ff W 12 ∧
    (ff 11=1 →
      ((2≤ff 12 ∧ ff 12≤5) ∨ (11≤ff 12 ∧ ff 12≤14)) ∧
      ff 12+2=d 12+9*backCarry ff W 12 ∧
      e 12=d 12 ∧ backCarry e (W+2) 12=0 ∧ carry e 13=0) ∧
    (ff 11=9 →
      13≤ff 12 ∧ ff 12≤16 ∧ ff 12=d 12+9 ∧
      e 12=d 12+9 ∧ backCarry ff W 12=1 ∧
      backCarry e (W+2) 12=1 ∧ carry e 13=1))) ∧
     (s 12=9 ∧ v 12=9 ∧
    backCarry s (N+1) 13=0 ∧ backCarry v (N+1) 13=0 ∧
    carry d 13=0 ∧ carry u 13=1 ∧ carry r 13=0 ∧
    carry s 13=1 ∧ carry v 13=1 ∧
    ((d 12=5 ∧ u 12=10 ∧ r 12=1 ∧ q 12=3 ∧
      backCarry d N 13=0 ∧ backCarry u N 13=1 ∧ backCarry r N 13=1 ∧
      backCarry q N 12=0 ∧ carry q 13=0) ∨
     (d 12=6 ∧ u 12=13 ∧ r 12=6 ∧ q 12=12 ∧
      backCarry d N 13=1 ∧ backCarry u N 13=0 ∧ backCarry r N 13=0 ∧
      backCarry q N 12=1 ∧ carry q 13=1))) ∧
     (ff 11=1 → ff 12=3 ∨ ff 12=4 ∨ ff 12=12 ∨ ff 12=13) ∧
     (ff 11=9 → ff 12=14 ∨ ff 12=15)) ∧
    (v 13=9 ∧ (s 13=4 ∨ s 13=9) ∧
    backCarry s (N+1) 14=0 ∧ backCarry v (N+1) 14=0 ∧
    carry v 14=1 ∧
    (q 12=3 → 7≤d 13 ∧ d 13≤9 ∧
      ((d 13=7 ∧ u 13=14 ∧ r 13=10 ∧ q 13=1 ∧ s 13=4 ∧ backCarry d N 14=0 ∧ backCarry u N 14=1 ∧ backCarry r N 14=1 ∧ backCarry q N 13=0 ∧ carry d 14=0 ∧ carry u 14=1 ∧ carry r 14=1 ∧ carry q 14=0 ∧ carry s 14=0) ∨
       (d 13=8 ∧ u 13=16 ∧ r 13=13 ∧ q 13=6 ∧ s 13=9 ∧ backCarry d N 14=0 ∧ backCarry u N 14=0 ∧ backCarry r N 14=0 ∧ backCarry q N 13=0 ∧ carry d 14=0 ∧ carry u 14=1 ∧ carry r 14=1 ∧ carry q 14=0 ∧ carry s 14=1) ∨
       (d 13=8 ∧ u 13=17 ∧ r 13=15 ∧ q 13=10 ∧ s 13=4 ∧ backCarry d N 14=1 ∧ backCarry u N 14=0 ∧ backCarry r N 14=0 ∧ backCarry q N 13=1 ∧ carry d 14=0 ∧ carry u 14=1 ∧ carry r 14=1 ∧ carry q 14=1 ∧ carry s 14=0) ∨
       (d 13=9 ∧ u 13=18 ∧ r 13=17 ∧ q 13=15 ∧ s 13=9 ∧ backCarry d N 14=0 ∧ backCarry u N 14=0 ∧ backCarry r N 14=1 ∧ backCarry q N 13=1 ∧ carry d 14=0 ∧ carry u 14=1 ∧ carry r 14=1 ∧ carry q 14=1 ∧ carry s 14=1))) ∧
    (q 12=12 → 10≤d 13 ∧ d 13≤11 ∧
      ((d 13=10 ∧ u 13=1 ∧ r 13=3 ∧ q 13=6 ∧ s 13=9 ∧ backCarry d N 14=1 ∧ backCarry u N 14=0 ∧ backCarry r N 14=0 ∧ backCarry q N 13=0 ∧ carry d 14=1 ∧ carry u 14=0 ∧ carry r 14=0 ∧ carry q 14=0 ∧ carry s 14=1) ∨
       (d 13=11 ∧ u 13=2 ∧ r 13=5 ∧ q 13=10 ∧ s 13=4 ∧ backCarry d N 14=0 ∧ backCarry u N 14=0 ∧ backCarry r N 14=0 ∧ backCarry q N 13=1 ∧ carry d 14=1 ∧ carry u 14=0 ∧ carry r 14=0 ∧ carry q 14=1 ∧ carry s 14=0) ∨
       (d 13=11 ∧ u 13=3 ∧ r 13=7 ∧ q 13=15 ∧ s 13=9 ∧ backCarry d N 14=1 ∧ backCarry u N 14=0 ∧ backCarry r N 14=1 ∧ backCarry q N 13=1 ∧ carry d 14=1 ∧ carry u 14=0 ∧ carry r 14=0 ∧ carry q 14=1 ∧ carry s 14=1)))) ∧
    (7≤a 13 ∧ a 13≤9 ∧ 11≤e 13 ∧ e 13≤14 ∧
    backCarry a (W+1) 13=0 ∧ backCarry e (W+2) 13=1 ∧
    carry a 14=0 ∧ carry e 14=1 ∧
    carry ff 14=backCarry ff W 13 ∧
    ((ff 12=3 ∨ ff 12=12) →
      (ff 13=4 ∨ ff 13=5 ∨ ff 13=6 ∨
       ff 13=13 ∨ ff 13=14 ∨ ff 13=15) ∧
      a 13=d 13 ∧ e 13=d 13+4 ∧
      ff 13+3=d 13+9*backCarry ff W 13) ∧
    ((ff 12=4 ∨ ff 12=13) →
      (ff 13=4 ∨ ff 13=5 ∨ ff 13=13 ∨ ff 13=14) ∧
      a 13+2=d 13 ∧ e 13=d 13+3 ∧
      ff 13+6=d 13+9*backCarry ff W 13))
  have hPrevious := actual_high_seventeen_double_zero_twelfth_nine_profiles
    t W f ht hf hRoom hPrefix hPal hF7 hF8 hF9 hF10 (Or.inl hF11)
  have hRoom14 : 14≤W := hPrevious.1
  have hAdm := NormalizationBridge.canonical_admissible
    (orbit 196 (t-3)) f W hf
  have hPhysical :=
    HighSeventeenZeroForwardGuard.high_seventeen_double_zero_thirteenth_one_corridor
      ff W hAdm (by omega) hPrefix hF7 hF8 hF9 hF10 hF11
  rcases hPhysical with ⟨hSame,hS,hSNg,hVNg,hWNg,hRestrict⟩
  have hSameActual : iterPairs (columnSum f W) W 7=(W+4,s) := by
    simpa only [N,Nat.add_assoc] using hSame
  have hGuards := actual_seven_step_guards t W f s ht hf hSameActual
    hSNg hVNg hWNg hPal
  have hPorts := hRestrict
    (hGuards 7 (by omega)) (hGuards 8 (by omega))
    (hGuards 10 (by omega)) (hGuards 11 (by omega))
    (hGuards 13 (by omega))
  exact ⟨hRoom14,hSame,hS,hSNg,hVNg,hWNg,hPorts⟩

#print axioms actual_high_seventeen_double_zero_thirteenth_one_corridor

theorem actual_high_seventeen_one_three_thirteenth_not_six_fifteen
    (t W : Nat) (f : Nat → Nat) (ht : 3≤t)
    (hf : Canonical (orbit 196 (t-3)) f W) (hRoom : 9≤W)
    (hPrefix : [columnSum f W 0,columnSum f W 1,columnSum f W 2,
      columnSum f W 3,columnSum f W 4,columnSum f W 5,
      columnSum f W 6]=[18,16,13,5,17,6,9]) :
    Palindrome (orbit 196 (t+7)) →
    columnSum f W 7=17 → columnSum f W 8=0 → columnSum f W 9=0 →
    columnSum f W 10=9 → columnSum f W 11=1 → columnSum f W 12=3 →
    columnSum f W 13≠6 ∧ columnSum f W 13≠15 := by
  intro hPal hF7 hF8 hF9 hF10 hF11 hF12
  let ff := columnSum f W
  let N := W+3
  let a := nextColumns ff W
  let e := nextColumns a (W+1)
  let d := nextColumns e (W+2)
  let u := nextColumns d N
  let r := nextColumns u N
  let q := nextColumns r N
  let s := nextColumns q N
  let v := nextColumns s (N+1)
  have hPrevious := actual_high_seventeen_double_zero_thirteenth_one_corridor
    t W f ht hf hRoom hPrefix hPal hF7 hF8 hF9 hF10 hF11
  have hRoom14 : 14≤W := hPrevious.1
  have hAdm := NormalizationBridge.canonical_admissible
    (orbit 196 (t-3)) f W hf
  have hImpossible : ff 13=6 ∨ ff 13=15 → False := by
    intro hBad
    have hPhysical :=
      HighSeventeenZeroForwardGuard.high_seventeen_one_three_six_fifteen_impossible
        ff W hAdm (by omega) hPrefix hF7 hF8 hF9 hF10 hF11 hF12 hBad
    rcases hPhysical with ⟨hSame,hS,hSNg,hVNg,hWNg,hRestrict⟩
    have hSameActual : iterPairs (columnSum f W) W 7=(W+4,s) := by
      simpa only [N,Nat.add_assoc] using hSame
    have hGuards := actual_seven_step_guards t W f s ht hf hSameActual
      hSNg hVNg hWNg hPal
    exact hRestrict
      (hGuards 7 (by omega)) (hGuards 8 (by omega))
      (hGuards 10 (by omega)) (hGuards 11 (by omega))
      (hGuards 13 (by omega))
  constructor
  · intro hSix
    exact hImpossible (Or.inl hSix)
  · intro hFifteen
    exact hImpossible (Or.inr hFifteen)

#print axioms actual_high_seventeen_one_three_thirteenth_not_six_fifteen

theorem actual_high_seventeen_one_four_next_candidates
    (t W : Nat) (f : Nat → Nat) (ht : 3≤t)
    (hf : Canonical (orbit 196 (t-3)) f W) (hRoom : 9≤W)
    (hPrefix : [columnSum f W 0,columnSum f W 1,columnSum f W 2,
      columnSum f W 3,columnSum f W 4,columnSum f W 5,
      columnSum f W 6]=[18,16,13,5,17,6,9]) :
    Palindrome (orbit 196 (t+7)) →
    columnSum f W 7=17 → columnSum f W 8=0 → columnSum f W 9=0 →
    columnSum f W 10=9 → columnSum f W 11=1 → columnSum f W 12=4 →
    (columnSum f W 13=4 ∨ columnSum f W 13=13) →
    (columnSum f W 14=2 ∨ columnSum f W 14=4 ∨
      columnSum f W 14=11 ∨ columnSum f W 14=13) := by
  intro hPal hF7 hF8 hF9 hF10 hF11 hF12 hF13
  let ff := columnSum f W
  let N := W+3
  let a := nextColumns ff W
  let e := nextColumns a (W+1)
  let d := nextColumns e (W+2)
  let u := nextColumns d N
  let r := nextColumns u N
  let q := nextColumns r N
  let s := nextColumns q N
  let v := nextColumns s (N+1)
  have hPrevious := actual_high_seventeen_double_zero_thirteenth_one_corridor
    t W f ht hf hRoom hPrefix hPal hF7 hF8 hF9 hF10 hF11
  have hRoom14 : 14≤W := hPrevious.1
  have hAdm := NormalizationBridge.canonical_admissible
    (orbit 196 (t-3)) f W hf
  have hPhysical :=
    HighSeventeenZeroForwardGuard.high_seventeen_one_four_next_candidates
      ff W hAdm (by omega) hPrefix hF7 hF8 hF9 hF10 hF11 hF12 hF13
  rcases hPhysical with ⟨hSame,hS,hSNg,hVNg,hWNg,hRestrict⟩
  have hSameActual : iterPairs (columnSum f W) W 7=(W+4,s) := by
    simpa only [N,Nat.add_assoc] using hSame
  have hGuards := actual_seven_step_guards t W f s ht hf hSameActual
    hSNg hVNg hWNg hPal
  have hPorts := hRestrict
    (hGuards 7 (by omega)) (hGuards 8 (by omega))
    (hGuards 10 (by omega)) (hGuards 11 (by omega))
    (hGuards 13 (by omega))
  exact hPorts.2.1

#print axioms actual_high_seventeen_one_four_next_candidates

theorem actual_high_seventeen_one_five_fourteen_next_candidates
    (t W : Nat) (f : Nat → Nat) (ht : 3≤t)
    (hf : Canonical (orbit 196 (t-3)) f W) (hRoom : 9≤W)
    (hPrefix : [columnSum f W 0,columnSum f W 1,columnSum f W 2,
      columnSum f W 3,columnSum f W 4,columnSum f W 5,
      columnSum f W 6]=[18,16,13,5,17,6,9]) :
    Palindrome (orbit 196 (t+7)) →
    columnSum f W 7=17 → columnSum f W 8=0 → columnSum f W 9=0 →
    columnSum f W 10=9 → columnSum f W 11=1 → columnSum f W 12=4 →
    (columnSum f W 13=5 ∨ columnSum f W 13=14) →
    (columnSum f W 14=2 ∨ columnSum f W 14=3 ∨
      columnSum f W 14=11 ∨ columnSum f W 14=12) := by
  intro hPal hF7 hF8 hF9 hF10 hF11 hF12 hF13
  let ff := columnSum f W
  let N := W+3
  let a := nextColumns ff W
  let e := nextColumns a (W+1)
  let d := nextColumns e (W+2)
  let u := nextColumns d N
  let r := nextColumns u N
  let q := nextColumns r N
  let s := nextColumns q N
  let v := nextColumns s (N+1)
  have hPrevious := actual_high_seventeen_double_zero_thirteenth_one_corridor
    t W f ht hf hRoom hPrefix hPal hF7 hF8 hF9 hF10 hF11
  have hRoom14 : 14≤W := hPrevious.1
  have hAdm := NormalizationBridge.canonical_admissible
    (orbit 196 (t-3)) f W hf
  have hPhysical :=
    HighSeventeenZeroForwardGuard.high_seventeen_one_five_fourteen_next_candidates
      ff W hAdm (by omega) hPrefix hF7 hF8 hF9 hF10 hF11 hF12 hF13
  rcases hPhysical with ⟨hSame,hS,hSNg,hVNg,hWNg,hRestrict⟩
  have hSameActual : iterPairs (columnSum f W) W 7=(W+4,s) := by
    simpa only [N,Nat.add_assoc] using hSame
  have hGuards := actual_seven_step_guards t W f s ht hf hSameActual
    hSNg hVNg hWNg hPal
  have hPorts := hRestrict
    (hGuards 7 (by omega)) (hGuards 8 (by omega))
    (hGuards 10 (by omega)) (hGuards 11 (by omega))
    (hGuards 13 (by omega))
  exact hPorts.2.1

#print axioms actual_high_seventeen_one_five_fourteen_next_candidates

theorem actual_high_seventeen_zero_all_guards
    (t W : Nat) (f : Nat → Nat) (ht : 3≤t)
    (hf : Canonical (orbit 196 (t-3)) f W) (hRoom : 9≤W)
    (hPrefix : [columnSum f W 0,columnSum f W 1,columnSum f W 2,
      columnSum f W 3,columnSum f W 4,columnSum f W 5,
      columnSum f W 6]=[18,16,13,5,17,6,9])  :
    Palindrome (orbit 196 (t+7)) →
    columnSum f W 7=17 → columnSum f W 8=0 →
    let ff := columnSum f W
    let N := W+3
    let a := nextColumns ff W
    let e := nextColumns a (W+1)
    let d := nextColumns e (W+2)
    let u := nextColumns d N
    let r := nextColumns u N
    let q := nextColumns r N
    let s := nextColumns q N
    let v := nextColumns s (N+1)
    ∀ i, i<N+1 →
      _root_.Direct196Nongrowth.DoubleLowGuard (s i)
        (carry s i+carry s (N+1-1-i))
        (carry v i+carry v (N+1-1-i)) := by
  intro hPal hF7 hF8
  let ff := columnSum f W
  let N := W+3
  let a := nextColumns ff W
  let e := nextColumns a (W+1)
  let d := nextColumns e (W+2)
  let u := nextColumns d N
  let r := nextColumns u N
  let q := nextColumns r N
  let s := nextColumns q N
  let v := nextColumns s (N+1)
  change ∀ i, i<N+1 →
    _root_.Direct196Nongrowth.DoubleLowGuard (s i)
      (carry s i+carry s (N+1-1-i))
      (carry v i+carry v (N+1-1-i))
  have hFrame := actual_high_seventeen_zero_guard_profiles
    t W f ht hf hRoom hPrefix hPal hF7 hF8
  have hSameActual : iterPairs (columnSum f W) W 7=(W+4,s) := by
    simpa only [N,Nat.add_assoc] using hFrame.1
  have hGuards := actual_seven_step_guards t W f s ht hf hSameActual
    hFrame.2.2.1 hFrame.2.2.2.1 hFrame.2.2.2.2.1 hPal
  simpa only [N,Nat.add_assoc] using hGuards
#print axioms actual_high_seventeen_zero_all_guards

end P196.Direct196Nongrowth.HighSeventeenZeroActualGuard
