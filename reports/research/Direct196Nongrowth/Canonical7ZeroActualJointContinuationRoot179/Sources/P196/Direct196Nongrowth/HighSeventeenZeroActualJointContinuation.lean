import P196.Direct196Nongrowth.HighSeventeenZeroActualAllowedRows
import P196.Direct196Nongrowth.ThreeGrowingZeroFollowingJointContinuation

/-!
SOURCE_ONLY_UNCOMPILED.
An adjacent consequence of the unchanged canonical7 ZERO actual context.
The thirteen caller inputs are literal: original7 plus SAME Pal(t+7),
F7=17,F8=F9=0,F10=9,F11=0. No new width, residue, selector or first-hit
assumption is added. The sealed actual13 supplies carry S12=1 before the
all-column guard at12 excludes residue2. Every raw joint56 input is supplied
from the same concrete rows and public exports. The F-nine successor has
strict room; the F-eighteen branch retains its boundary without an extra
F13 range. This module changes no earlier export, wrapper or original24.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.HighSeventeenZeroActualJointContinuation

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

theorem actual_high_seventeen_zero_joint_continuation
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
    carry s 12=1 ∧
    d 12=9 ∧ carry v 11=1 ∧
    (2*(carry s 11+backCarry s (N+1) 12)+
      (carry v 11+backCarry v (N+1) 12)≤5) ∧
    a 13=d 13 ∧
    ((ff 12=9 ∧ backCarry ff W 12=0 ∧ carry ff 13=0 ∧
      13<W ∧ a 13=ff 13+9) ∨
     (ff 12=18 ∧ backCarry ff W 12=1 ∧ carry ff 13=1)) ∧
    ((r 11=4 ∧ q 11=10 ∧ s 11=9 ∧ r 12=18 ∧
      q 12=17 ∧ s 12=9 ∧ (v 11=0 ∨ v 11=9) ∧
      backCarry u N 13=0 ∧ backCarry r N 13=1 ∧
      (d 13=9 ∨ (12≤d 13 ∧ d 13≤14)) ∧
      (ff 12=9 → ff 13=0 ∨ (3≤ff 13 ∧ ff 13≤5))) ∨
     (r 11=5 ∧ q 11=11 ∧ s 11=10 ∧ r 12=9 ∧
      q 12=18 ∧ s 12=11 ∧ v 11=2 ∧
      backCarry u N 13=1 ∧ backCarry r N 13=0 ∧
      (d 13=9 ∨ (14≤d 13 ∧ d 13≤17)) ∧
      (ff 12=9 → ff 13=0 ∨ (5≤ff 13 ∧ ff 13≤8)))) := by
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
  change carry s 12=1 ∧
    d 12=9 ∧ carry v 11=1 ∧
    (2*(carry s 11+backCarry s (N+1) 12)+
      (carry v 11+backCarry v (N+1) 12)≤5) ∧
    a 13=d 13 ∧
    ((ff 12=9 ∧ backCarry ff W 12=0 ∧ carry ff 13=0 ∧
      13<W ∧ a 13=ff 13+9) ∨
     (ff 12=18 ∧ backCarry ff W 12=1 ∧ carry ff 13=1)) ∧
    ((r 11=4 ∧ q 11=10 ∧ s 11=9 ∧ r 12=18 ∧
      q 12=17 ∧ s 12=9 ∧ (v 11=0 ∨ v 11=9) ∧
      backCarry u N 13=0 ∧ backCarry r N 13=1 ∧
      (d 13=9 ∨ (12≤d 13 ∧ d 13≤14)) ∧
      (ff 12=9 → ff 13=0 ∨ (3≤ff 13 ∧ ff 13≤5))) ∨
     (r 11=5 ∧ q 11=11 ∧ s 11=10 ∧ r 12=9 ∧
      q 12=18 ∧ s 12=11 ∧ v 11=2 ∧
      backCarry u N 13=1 ∧ backCarry r N 13=0 ∧
      (d 13=9 ∨ (14≤d 13 ∧ d 13≤17)) ∧
      (ff 12=9 → ff 13=0 ∨ (5≤ff 13 ∧ ff 13≤8))))
  have hSealed :=
    P196.Direct196Nongrowth.HighSeventeenZeroActualAllowedRows.actual_high_seventeen_zero_next_nine_allowed_rows
      t W f ht hf hRoom hPrefix hPal hF7 hF8 hF9 hF10 hF11
  have hSLow12 : carry s 12=1 := hSealed.2.1
  have hAdm := NormalizationBridge.canonical_admissible
    (orbit 196 (t-3)) f W hf
  have hSeed :=
    P196.Direct196Nongrowth.HighSeventeenZeroActualGuard.actual_high_seventeen_double_zero_initial_growth
      t W f ht hf hRoom hPrefix hF7 hF8 hF9
  rcases hSeed with
    ⟨hRoom12,_hSeedFG,_hSeedAG,_hSeedEG,_hSeedA,_hSeedE,_hSeedD,
      _hA8,_hE8,hA9,hE9,hFLow10,hALow10,hELow10⟩
  rcases scalar_actual_zero_room W hRoom12 with
    ⟨hOriginalRoom,_hFutureRoom,hGuardRoom7,hGuardRoom8,hGuardRoom10,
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
  have hNextResidue : s 12%5≠2 ∧ s 12%5≠3 :=
    scalar_guard_low_one (s 12) (carry s (W+4-1-12))
      (carry v 12+carry v (W+4-1-12))
      (by simpa only [hSLow12] using hGuards 12 hGuardRoom12)
  have hJoint :=
    P196.Direct196Nongrowth.ThreeGrowingZeroFollowingJointContinuation.three_growing_zero_following_joint_continuation
      ff a e d W 10 hAdm hA hE (by decide) hOriginalRoom
      hFG hAG hEG (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      hF9 hA9 hE9 hFLow10 hALow10 hELow10 hF10 hD10 hD11Small hF11
      u r q s hD hU hR hQ hDNG hUNG hRNG hQG
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      hQ10 ⟨hDLow11,hULow11,hRLow11,hQLow11⟩
      ⟨hUBack11,hRBack11⟩ hResidue11
      v hS hV hSNG (fun _ _ => rfl) hS10
      ⟨hSLow11,hSLow10,hVLow10⟩ hPreviousGuard hNextResidue
  exact ⟨hSLow12,hJoint⟩

#print axioms actual_high_seventeen_zero_joint_continuation

end P196.Direct196Nongrowth.HighSeventeenZeroActualJointContinuation
