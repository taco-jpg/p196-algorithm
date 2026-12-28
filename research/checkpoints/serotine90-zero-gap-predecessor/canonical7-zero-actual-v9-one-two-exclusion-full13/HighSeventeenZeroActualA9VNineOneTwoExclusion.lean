import P196.Direct196Nongrowth.HighSeventeenZeroActualGuard
import P196.Direct196Nongrowth.ThreeGrowingNineSmallFollowingRay
import P196.Direct196Nongrowth.ThreeGrowingNineZeroFollowingFutureRefinement
import P196.Direct196Nongrowth.HighSeventeenZeroNextNineRows
import P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneTwoExclusion

/-!
SOURCE_ONLY_UNCOMPILED.
The exact original13 canonical7 ZERO caller implies the conditional
v11=9 -> q14=9 -> s14=1 -> s15!=2. Its SAME actual frame supplies
guards13/14/15 internally. The six private helpers and the complete
frame/guard construction are retained from the reviewed actual V9-K
donor. The raw original61+SH1+SK2 obstruction is applied with all63
arguments; its arithmetic is not reproved. No F12 alternative, width,
palindrome, guard or residue hypothesis is added to the caller.
The original actual V9-K theorem remains unchanged in its own module.
This new attachment and the raw obstruction remain native-pending.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.HighSeventeenZeroActualA9VNineOneTwoExclusion

private theorem scalar_actual_zero_room (W : Nat) (hRoom : 12≤W) :
    11<W ∧ 12<W+3 ∧
    7<W+4 ∧ 8<W+4 ∧ 10<W+4 ∧ 11<W+4 ∧ 12<W+4 ∧
    W+4-1-10=W+4-11 := by
  omega

private theorem scalar_guard_sixteen (a b : Nat)
    (hGuard : _root_.Direct196Nongrowth.DoubleLowGuard 16 a b) :
    2*a+b≤5 := by
  unfold _root_.Direct196Nongrowth.DoubleLowGuard at hGuard
  omega

private theorem scalar_guard_low_one (x b c : Nat)
    (hGuard : _root_.Direct196Nongrowth.DoubleLowGuard x (1+b) c) :
    x%5≠2 ∧ x%5≠3 := by
  unfold _root_.Direct196Nongrowth.DoubleLowGuard at hGuard
  constructor <;> intro hBad <;> omega

private theorem scalar_actual_guard_thirteen (W : Nat) (hRoom : 12≤W) :
    13<W+4 ∧ W+4-1-13=W+4-14 := by
  omega

private theorem scalar_actual_guards_fourteen_fifteen (W : Nat) (hRoom : 12≤W) :
    14<W+4 ∧ 15<W+4 ∧
    W+4-1-14=W+4-15 ∧ W+4-1-15=W+4-16 := by
  omega

private theorem scalar_nine_ten_eleven_low (x c : Nat)
    (hCases : x=9 ∨ x=10 ∨ x=11) (hRec : c=(x+1)/10) :
    c=1 := by
  rcases hCases with hNine | hTen | hEleven
  · rw [hNine] at hRec
    exact hRec.trans (by decide)
  · rw [hTen] at hRec
    exact hRec.trans (by decide)
  · rw [hEleven] at hRec
    exact hRec.trans (by decide)

theorem actual_high_seventeen_zero_a9_v_nine_one_two_exclusion
    (t W : Nat) (f : Nat → Nat) (ht : 3≤t)
    (hf : Canonical (orbit 196 (t-3)) f W) (hRoom : 9≤W)
    (hPrefix : [columnSum f W 0,columnSum f W 1,columnSum f W 2,
      columnSum f W 3,columnSum f W 4,columnSum f W 5,
      columnSum f W 6]=[18,16,13,5,17,6,9]) :
    Palindrome (orbit 196 (t+7)) →
    columnSum f W 7=17 → columnSum f W 8=0 → columnSum f W 9=0 →
    columnSum f W 10=9 → columnSum f W 11=0 →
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
    v 11=9 → q 14=9 → s 14=1 → s 15≠2 := by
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
  have hAdm := NormalizationBridge.canonical_admissible
    (orbit 196 (t-3)) f W hf
  have hSeed :=
    P196.Direct196Nongrowth.HighSeventeenZeroActualGuard.actual_high_seventeen_double_zero_initial_growth
      t W f ht hf hRoom hPrefix hF7 hF8 hF9
  rcases hSeed with
    ⟨hRoom12,_hSeedFG,_hSeedAG,_hSeedEG,_hSeedA,_hSeedE,_hSeedD,
      _hA8,_hE8,hA9,hE9,hFLow10,hALow10,hELow10⟩
  rcases scalar_actual_zero_room W hRoom12 with
    ⟨hOriginalRoom,hFutureRoom,hGuardRoom7,hGuardRoom8,hGuardRoom10,
      hGuardRoom11,hGuardRoom12,hMirror10⟩
  rcases P196.Direct196Nongrowth.HighSeventeenZeroForwardGuard.high_seventeen_zero_full_frame
      ff W hAdm hRoom hPrefix hF7 hF8 with
    ⟨hSame,hFG,hAG,hEG,hDNG,hUNG,hRNG,hQG,
      hA,hE,hD,hU,hR,hQ,hS,hV,hSNG,hVNG,hNextVNG⟩
  have hSameActual : iterPairs (columnSum f W) W 7=(W+4,s) := by
    simpa only [N,Nat.add_assoc] using hSame
  have hGuards :=
    P196.Direct196Nongrowth.HighSeventeenZeroActualGuard.actual_seven_step_guards_public
      t W f s ht hf hSameActual hSNG hVNG hNextVNG hPal
  rcases P196.Direct196Nongrowth.HighSeventeenZeroForwardGuard.high_seventeen_double_zero_common_future_ports
      ff W hAdm hRoom12 hPrefix hF7 hF8 hF9 with
    ⟨_hCommonSame,_hCommonS,_hCommonSNG,_hCommonVNG,_hCommonNextVNG,hCommon⟩
  rcases hCommon (hGuards 7 hGuardRoom7) (hGuards 8 hGuardRoom8)
      (hGuards 10 hGuardRoom10) with
    ⟨_hF10Cases,hD10,hD11Small,_hS9,hS10,hQ10,
      hDLow11,hULow11,hRLow11,hQLow11,hSLow11,hSLow10,hVLow10,
      hUBack11,hRBack11⟩
  have hGuard10 := hGuards 10 hGuardRoom10
  rw [hMirror10] at hGuard10
  change _root_.Direct196Nongrowth.DoubleLowGuard (s 10)
    (carry s 10+backCarry s (N+1) 11)
    (carry v 10+backCarry v (N+1) 11) at hGuard10
  have hPreviousGuard :
      2*(carry s 10+backCarry s (N+1) 11)+
        (carry v 10+backCarry v (N+1) 11)≤5 :=
    scalar_guard_sixteen
      (carry s 10+backCarry s (N+1) 11)
      (carry v 10+backCarry v (N+1) 11)
      (by simpa only [hS10] using hGuard10)
  have hResidue11 : s 11%5≠2 ∧ s 11%5≠3 :=
    scalar_guard_low_one (s 11) (carry s (W+4-1-11))
      (carry v 11+carry v (W+4-1-11))
      (by simpa only [hSLow11] using hGuards 11 hGuardRoom11)
  have hZeroIFF :=
    P196.Direct196Nongrowth.ThreeGrowingNineSmallFollowingRay.three_growing_nine_small_following_zero_iff
      ff a e d W 10 hAdm hA hE (by decide) hOriginalRoom
      hFG hAG hEG (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      hF9 hA9 hE9 hFLow10 hALow10 hELow10 hF10 hD10 hD11Small
  have hDZero : d 11=0 := hZeroIFF.1.mp hF11
  have hFollowing :=
    P196.Direct196Nongrowth.ThreeGrowingNineZeroFollowingFutureRefinement.three_growing_zero_following_next_nine_with_future
      ff a e d W 10 hAdm hA hE (by decide) hOriginalRoom
      hFG hAG hEG (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      hF9 hA9 hE9 hFLow10 hALow10 hELow10 hF10 hD10 hD11Small hF11
      u r q s hD hU hR hQ hDNG hUNG hRNG hQG
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      hQ10 ⟨hDLow11,hULow11,hRLow11,hQLow11⟩
      ⟨hUBack11,hRBack11⟩ hResidue11
  have hD12 : d 12=9 := hFollowing.1
  have hRows :=
    P196.Direct196Nongrowth.HighSeventeenZeroNextNineRows.high_seventeen_zero_next_nine_correlated_rows
      d u r q s v N 11 hD hU hR hQ hS hV (by decide) hFutureRoom
      hDNG hUNG hRNG hQG hSNG
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl)
      ⟨hQ10,hS10⟩ hDZero
      ⟨hDLow11,hULow11,hRLow11,hQLow11,hSLow11,hSLow10,hVLow10⟩
      ⟨hUBack11,hRBack11⟩ hPreviousGuard hResidue11 hD12
  have hS11Cases : s 11=9 ∨ s 11=10 ∨ s 11=11 := by
    rcases hRows.2.2.2 with hAcase | hBcase | hCcase
    · exact Or.inl hAcase.2.2.1
    · exact Or.inr (Or.inl hBcase.2.2.1)
    · exact Or.inr (Or.inr hCcase.2.2.1)
  have hSLow12 : carry s 12=1 :=
    scalar_nine_ten_eleven_low (s 11) (carry s 12) hS11Cases
      (by
        change (s 11+carry s 11)/10=(s 11+1)/10
        rw [hSLow11])
  have hNextResidue : s 12%5≠2 ∧ s 12%5≠3 :=
    scalar_guard_low_one (s 12) (carry s (W+4-1-12))
      (carry v 12+carry v (W+4-1-12))
      (by simpa only [hSLow12] using hGuards 12 hGuardRoom12)
  intro hVNine hQExceptional hSHOne hSKTwo
  rcases scalar_actual_guard_thirteen W hRoom12 with
    ⟨hGuardRoom13,hMirror13⟩
  have hFollowingGuard := hGuards 13 hGuardRoom13
  rw [hMirror13] at hFollowingGuard
  change _root_.Direct196Nongrowth.DoubleLowGuard (s 13)
    (carry s 13+backCarry s (N+1) 14)
    (carry v 13+backCarry v (N+1) 14) at hFollowingGuard
  rcases scalar_actual_guards_fourteen_fifteen W hRoom12 with
    ⟨hGuardRoom14,hGuardRoom15,hMirror14,hMirror15⟩
  have hGuardH := hGuards 14 hGuardRoom14
  rw [hMirror14] at hGuardH
  change _root_.Direct196Nongrowth.DoubleLowGuard (s 14)
    (carry s 14+backCarry s (N+1) 15)
    (carry v 14+backCarry v (N+1) 15) at hGuardH
  have hGuardI := hGuards 15 hGuardRoom15
  rw [hMirror15] at hGuardI
  change _root_.Direct196Nongrowth.DoubleLowGuard (s 15)
    (carry s 15+backCarry s (N+1) 16)
    (carry v 15+backCarry v (N+1) 16) at hGuardI
  exact
    P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneTwoExclusion.three_growing_zero_following_a9_v_nine_exceptional_one_two_impossible
      ff a e d W 10 hAdm hA hE (by decide) hOriginalRoom
      hFG hAG hEG (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      hF9 hA9 hE9 hFLow10 hALow10 hELow10 hF10 hD10 hD11Small hF11
      u r q s hD hU hR hQ hDNG hUNG hRNG hQG
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      hQ10 ⟨hDLow11,hULow11,hRLow11,hQLow11⟩
      ⟨hUBack11,hRBack11⟩ hResidue11
      v hS hV hSNG (fun _ _ => rfl) hS10
      ⟨hSLow11,hSLow10,hVLow10⟩ hPreviousGuard hNextResidue
      hVNine hFollowingGuard hGuardH hQExceptional hGuardI hSHOne hSKTwo

#print axioms actual_high_seventeen_zero_a9_v_nine_one_two_exclusion

end P196.Direct196Nongrowth.HighSeventeenZeroActualA9VNineOneTwoExclusion
