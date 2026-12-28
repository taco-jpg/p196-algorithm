import P196.Direct196Nongrowth.HighSeventeenZeroActualJointContinuation

/-!
SOURCE_ONLY_UNCOMPILED.
The exact canonical7 ZERO actual context supplies all thirteen caller inputs.
Prefix symmetry first gives21<=W. In its F12=18 branch, symmetry gives25<=W;
the W25 central D/U/R carries contradict the retained reflected pairs01/10,
and W26 forces D13=18 beyond both retained continuation ranges. Thus27<=W
and the SAME F-to-A successor map are derived, never assumed.
The F18 branch is not excluded globally. No following guard, new residue,
new selector, independently chosen row, or actual branch occurrence is claimed.
The original source/export/wrapper modules are imported without edits.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.HighSeventeenZeroActualEighteenWidth

private def ScalarColumn (x l u r s : Nat) : Prop :=
  x ≤ 18 ∧ l ≤ 1 ∧ u ≤ 1 ∧ r ≤ 1 ∧ s ≤ 1 ∧
  10 * u ≤ x + l ∧ x + l ≤ 10 * u + 9 ∧
  10 * r ≤ x + s ∧ x + s ≤ 10 * r + 9

private theorem scalar_column_of_equations (x l u r s o p : Nat)
    (hx : x ≤ 18) (hl : l ≤ 1) (hu : u ≤ 1)
    (hr : r ≤ 1) (hs : s ≤ 1) (ho : o ≤ 9) (hp : p ≤ 9)
    (hLow : o + 10 * u = x + l) (hBack : p + 10 * r = x + s) :
    ScalarColumn x l u r s := by
  refine ⟨hx, hl, hu, hr, hs, ?_, ?_, ?_, ?_⟩ <;> omega

private theorem scalar_growing_index (L i : Nat)
    (hi0 : 0 < i) (hi : i < L) :
    L - i + 1 = L - (i - 1) := by
  omega

private theorem back_bit (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) : backCarry q L i ≤ 1 :=
  carry_bounded q L ha.2.2.1 (L - i) (Nat.sub_le _ _)

private theorem growing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi0 : 0 < i) (hi : i < L)
    (hGrow : carry q L = 1) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L (i - 1)) =
      q i + q (i - 1) + carry q i + backCarry q L i := by
  have he := next_column_overflow_interior q L i hi0 hi ha.2.2.2.1 hGrow
  have hind := scalar_growing_index L i hi0 hi
  rw [hind] at he
  exact he

private theorem column_constraints (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i<L) :
    q i≤18 ∧ carry q i≤1 ∧ carry q (i+1)≤1 ∧
    backCarry q L i≤1 ∧ backCarry q L (i+1)≤1 ∧
    10*carry q (i+1)≤q i+carry q i ∧
    q i+carry q i≤10*carry q (i+1)+9 ∧
    10*backCarry q L i≤q i+backCarry q L (i+1) ∧
    q i+backCarry q L (i+1)≤10*backCarry q L i+9 := by

  exact scalar_column_of_equations
    (q i) (carry q i) (carry q (i+1))
    (backCarry q L i) (backCarry q L (i+1))
    (output q i) (backOutput q L i)
    (ha.2.2.1 i hi)
    (carry_bounded q L ha.2.2.1 i (Nat.le_of_lt hi))
    (carry_bounded q L ha.2.2.1 (i+1) (Nat.succ_le_of_lt hi))
    (back_bit q L i ha) (back_bit q L (i+1) ha)
    (output_bounded q i) (output_bounded q (L-1-i))
    (column_equation q i) (back_column_equation q L i ha.2.2.2.1 hi)


private theorem scalar_nongrowing_index (L i : Nat) :
    L - 1 - i = L - (i + 1) := by
  omega

private theorem nongrowing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) (hGrow : carry q L = 0) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L i) =
      2 * q i + carry q i + backCarry q L (i + 1) := by
  have he := next_column_no_overflow q L i hi ha.2.2.2.1 hGrow
  have hind := scalar_nongrowing_index L i
  rw [hind] at he
  exact he



private theorem scalar_below_twenty_one (W : Nat)
    (hRoom : 12≤W) (hSmall : ¬21≤W) :
    W=12 ∨ W=13 ∨ W=14 ∨ W=15 ∨ W=16 ∨ W=17 ∨
    W=18 ∨ W=19 ∨ W=20 := by
  omega

private theorem scalar_below_twenty_five (W : Nat)
    (hRoom : 21≤W) (hSmall : ¬25≤W) :
    W=21 ∨ W=22 ∨ W=23 ∨ W=24 := by
  omega

private theorem scalar_after_two_boundaries (W : Nat)
    (hRoom : 25≤W) (hNot25 : W≠25) (hNot26 : W≠26) :
    27≤W := by
  omega

private theorem scalar_source_room (W : Nat) (hRoom : 25≤W) :
    13<W ∧ 11≤W+3 := by
  omega

private theorem scalar_nine_eighteen_false (x : Nat)
    (hNine : x=9) (hEighteen : x=18) : False := by
  omega

private theorem scalar_A9_bounds (x : Nat)
    (hRange : x=9 ∨ (12≤x ∧ x≤14)) : 9≤x ∧ x≤17 := by
  omega

private theorem scalar_B_bounds (x : Nat)
    (hRange : x=9 ∨ (14≤x ∧ x≤17)) : 9≤x ∧ x≤17 := by
  omega

private theorem scalar_small_low (x c : Nat)
    (hx : x≤1) (hc : c≤1) : (x+c)/10=0 := by
  omega

private theorem scalar_eighteen_low (c : Nat) (hc : c≤1) :
    (18+c)/10=1 := by
  omega

private theorem scalar_high_back (x b z : Nat)
    (hx : 10≤x) (hb : b≤1) (hUpper : x+z≤10*b+9) : b=1 := by
  omega

private theorem scalar_center_r_high (y c : Nat)
    (hEq : y+20=36+c+1) : 10≤y := by
  omega

private theorem scalar_eighteen_successor_cases (x y c b z : Nat)
    (hx : x≤18) (hc : c≤1) (hb : b≤1) (hz : z≤1)
    (hLowMin : 10*c≤x+1) (hLowMax : x+1≤10*c+9)
    (hBackMin : 10*b≤x+z) (hBackMax : x+z≤10*b+9)
    (hMap : y+10*(c+1)=x+18+1+b) (hy : 9≤y) :
    (x≤8 ∧ y=x+9 ∧ b=0 ∧ c=0) ∨
    (9≤x ∧ y=x ∧ b=1 ∧ c=1) := by
  by_cases hSmall : x≤8
  · have hC : c=0 := by omega
    have hB : b=0 := by omega
    have hY : y=x+9 := by omega
    exact Or.inl ⟨hSmall,hY,hB,hC⟩
  · have hLarge : 9≤x := by omega
    have hC : c=1 := by omega
    have hB : b=1 := by omega
    have hY : y=x := by omega
    exact Or.inr ⟨hLarge,hY,hB,hC⟩

private theorem scalar_source_zero (x y : Nat) (hx : x=0)
    (hRelation : (x≤8 ∧ y=x+9) ∨ (9≤x ∧ y=x)) : y=9 := by
  rcases hRelation with hSmall | hLarge <;> omega

private theorem scalar_source_eighteen (x y : Nat) (hx : x=18)
    (hRelation : (x≤8 ∧ y=x+9) ∨ (9≤x ∧ y=x)) : y=18 := by
  rcases hRelation with hSmall | hLarge <;> omega

private theorem scalar_eighteen_upper_false (y : Nat)
    (hEq : y=18) (hUpper : y≤17) : False := by
  omega

private theorem scalar_A9_source_range (x y : Nat)
    (hRelation : (x≤8 ∧ y=x+9) ∨ (9≤x ∧ y=x))
    (hRange : y=9 ∨ (12≤y ∧ y≤14)) :
    (x=0 ∨ (3≤x ∧ x≤5)) ∨ (x=9 ∨ (12≤x ∧ x≤14)) := by
  rcases hRelation with hSmall | hLarge
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

private theorem scalar_B_source_range (x y : Nat)
    (hRelation : (x≤8 ∧ y=x+9) ∨ (9≤x ∧ y=x))
    (hRange : y=9 ∨ (14≤y ∧ y≤17)) :
    (x=0 ∨ (5≤x ∧ x≤8)) ∨ (x=9 ∨ (14≤x ∧ x≤17)) := by
  rcases hRelation with hSmall | hLarge
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)


private theorem fixed_zero_prefix_room (ff : Nat → Nat) (W : Nat)
    (hF : Admissible W ff) (hRoom : 12≤W)
    (hPrefix : [ff 0,ff 1,ff 2,ff 3,ff 4,ff 5,ff 6]=[18,16,13,5,17,6,9])
    (hF7 : ff 7=17) (hF9 : ff 9=0) (hF10 : ff 10=9) (hF11 : ff 11=0) :
    21≤W := by
  have hF0 : ff 0=18 := congrArg (fun xs : List Nat => xs[0]?.getD 0) hPrefix
  have hF1 : ff 1=16 := congrArg (fun xs : List Nat => xs[1]?.getD 0) hPrefix
  have hF2 : ff 2=13 := congrArg (fun xs : List Nat => xs[2]?.getD 0) hPrefix
  have hF3 : ff 3=5 := congrArg (fun xs : List Nat => xs[3]?.getD 0) hPrefix
  have hF4 : ff 4=17 := congrArg (fun xs : List Nat => xs[4]?.getD 0) hPrefix
  have hF5 : ff 5=6 := congrArg (fun xs : List Nat => xs[5]?.getD 0) hPrefix
  have hF6 : ff 6=9 := congrArg (fun xs : List Nat => xs[6]?.getD 0) hPrefix
  apply Classical.byContradiction
  intro hSmall
  rcases scalar_below_twenty_one W hRoom hSmall with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hSym : ff 0=ff 11 := hF.2.2.2.1 0 (by decide)
    exact (by decide : 18≠0) (hF0.symm.trans (hSym.trans hF11))
  · have hSym : ff 1=ff 11 := hF.2.2.2.1 1 (by decide)
    exact (by decide : 16≠0) (hF1.symm.trans (hSym.trans hF11))
  · have hSym : ff 2=ff 11 := hF.2.2.2.1 2 (by decide)
    exact (by decide : 13≠0) (hF2.symm.trans (hSym.trans hF11))
  · have hSym : ff 3=ff 11 := hF.2.2.2.1 3 (by decide)
    exact (by decide : 5≠0) (hF3.symm.trans (hSym.trans hF11))
  · have hSym : ff 4=ff 11 := hF.2.2.2.1 4 (by decide)
    exact (by decide : 17≠0) (hF4.symm.trans (hSym.trans hF11))
  · have hSym : ff 5=ff 11 := hF.2.2.2.1 5 (by decide)
    exact (by decide : 6≠0) (hF5.symm.trans (hSym.trans hF11))
  · have hSym : ff 6=ff 11 := hF.2.2.2.1 6 (by decide)
    exact (by decide : 9≠0) (hF6.symm.trans (hSym.trans hF11))
  · have hSym : ff 7=ff 11 := hF.2.2.2.1 7 (by decide)
    exact (by decide : 17≠0) (hF7.symm.trans (hSym.trans hF11))
  · have hSym : ff 9=ff 10 := hF.2.2.2.1 9 (by decide)
    exact (by decide : 0≠9) (hF9.symm.trans (hSym.trans hF10))

private theorem fixed_eighteen_prefix_room (ff : Nat → Nat) (W : Nat)
    (hF : Admissible W ff) (hRoom : 21≤W)
    (hF8 : ff 8=0) (hF9 : ff 9=0) (hF10 : ff 10=9)
    (hF11 : ff 11=0) (hF12 : ff 12=18) : 25≤W := by
  apply Classical.byContradiction
  intro hSmall
  rcases scalar_below_twenty_five W hRoom hSmall with rfl | rfl | rfl | rfl
  · have hSym : ff 12=ff 8 := hF.2.2.2.1 12 (by decide)
    exact (by decide : 18≠0) (hF12.symm.trans (hSym.trans hF8))
  · have hSym : ff 12=ff 9 := hF.2.2.2.1 12 (by decide)
    exact (by decide : 18≠0) (hF12.symm.trans (hSym.trans hF9))
  · have hSym : ff 12=ff 10 := hF.2.2.2.1 12 (by decide)
    exact (by decide : 18≠9) (hF12.symm.trans (hSym.trans hF10))
  · have hSym : ff 12=ff 11 := hF.2.2.2.1 12 (by decide)
    exact (by decide : 18≠0) (hF12.symm.trans (hSym.trans hF11))

private theorem central_nine_two_nongrowth_bits
    (d u r : Nat → Nat)
    (hd : Admissible 28 d) (hu : Admissible 28 u) (hr : Admissible 28 r)
    (hDNG : carry d 28=0) (hUNG : carry u 28=0)
    (hDU : ∀ j, j<28 → nextColumns d 28 j=u j)
    (hUR : ∀ j, j<28 → nextColumns u 28 j=r j)
    (hD13 : d 13=9) (hDL13 : carry d 13=0) :
    backCarry u 28 13=1 ∧ backCarry r 28 13=1 := by
  have hSymD : d 13=d 14 := hd.2.2.2.1 13 (by decide)
  have hD14 : d 14=9 := hSymD.symm.trans hD13
  have hDL14 : carry d 14=0 := by
    change (d 13+carry d 13)/10=0
    rw [hD13,hDL13]
  have hDL15 : carry d 15=0 := by
    change (d 14+carry d 14)/10=0
    rw [hD14,hDL14]
  have hDB13 : backCarry d 28 13=0 := hDL15
  have hDB14 : backCarry d 28 14=0 := hDL14
  have hDMap := nongrowing_balance d 28 13 hd (by decide) hDNG
  rw [hDU 13 (by decide)] at hDMap
  have hU13 : u 13=18 := by
    simpa only [hDL14,hDB13,hD13,hDL13,hDB14,Nat.add_zero,Nat.mul_zero] using hDMap
  have hSymU : u 13=u 14 := hu.2.2.2.1 13 (by decide)
  have hU14 : u 14=18 := hSymU.symm.trans hU13
  have hUL13Bit := carry_bounded u 28 hu.2.2.1 13 (by decide)
  have hUL14 : carry u 14=1 := by
    change (u 13+carry u 13)/10=1
    rw [hU13]
    exact scalar_eighteen_low (carry u 13) hUL13Bit
  have hUL15 : carry u 15=1 := by
    change (u 14+carry u 14)/10=1
    rw [hU14,hUL14]
  have hUB13 : backCarry u 28 13=1 := hUL15
  have hUB14 : backCarry u 28 14=1 := hUL14
  have hUMap := nongrowing_balance u 28 13 hu (by decide) hUNG
  rw [hUR 13 (by decide)] at hUMap
  have hRHigh : 10≤r 13 :=
    scalar_center_r_high (r 13) (carry u 13)
      (by simpa only [hUL14,hUB13,hU13,hUB14] using hUMap)
  have hRColumn := column_constraints r 28 13 hr (by decide)
  have hRB13 : backCarry r 28 13=1 :=
    scalar_high_back (r 13) (backCarry r 28 13) (backCarry r 28 14)
      hRHigh hRColumn.2.2.2.1 hRColumn.2.2.2.2.2.2.2.2
  exact ⟨hUB13,hRB13⟩

theorem actual_high_seventeen_zero_eighteen_width_and_successor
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
    21≤W ∧
    (ff 12=18 →
      27≤W ∧ 13<W ∧ a 13=d 13 ∧
      backCarry ff W 12=1 ∧ carry ff 13=1 ∧
      ((ff 13≤8 ∧ d 13=ff 13+9 ∧ backCarry ff W 13=0 ∧ carry ff 14=0) ∨
       (9≤ff 13 ∧ d 13=ff 13 ∧ backCarry ff W 13=1 ∧ carry ff 14=1)) ∧
      ((r 11=4 ∧ q 11=10 ∧ s 11=9 ∧ r 12=18 ∧ q 12=17 ∧ s 12=9 ∧
        (v 11=0 ∨ v 11=9) ∧ backCarry u N 13=0 ∧ backCarry r N 13=1 ∧
        (d 13=9 ∨ (12≤d 13 ∧ d 13≤14)) ∧
        ((ff 13=0 ∨ (3≤ff 13 ∧ ff 13≤5)) ∨
         (ff 13=9 ∨ (12≤ff 13 ∧ ff 13≤14)))) ∨
       (r 11=5 ∧ q 11=11 ∧ s 11=10 ∧ r 12=9 ∧ q 12=18 ∧ s 12=11 ∧
        v 11=2 ∧ backCarry u N 13=1 ∧ backCarry r N 13=0 ∧
        (d 13=9 ∨ (14≤d 13 ∧ d 13≤17)) ∧
        ((ff 13=0 ∨ (5≤ff 13 ∧ ff 13≤8)) ∨
         (ff 13=9 ∨ (14≤ff 13 ∧ ff 13≤17)))))) := by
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
  change 21≤W ∧
    (ff 12=18 →
      27≤W ∧ 13<W ∧ a 13=d 13 ∧
      backCarry ff W 12=1 ∧ carry ff 13=1 ∧
      ((ff 13≤8 ∧ d 13=ff 13+9 ∧ backCarry ff W 13=0 ∧ carry ff 14=0) ∨
       (9≤ff 13 ∧ d 13=ff 13 ∧ backCarry ff W 13=1 ∧ carry ff 14=1)) ∧
      ((r 11=4 ∧ q 11=10 ∧ s 11=9 ∧ r 12=18 ∧ q 12=17 ∧ s 12=9 ∧
        (v 11=0 ∨ v 11=9) ∧ backCarry u N 13=0 ∧ backCarry r N 13=1 ∧
        (d 13=9 ∨ (12≤d 13 ∧ d 13≤14)) ∧
        ((ff 13=0 ∨ (3≤ff 13 ∧ ff 13≤5)) ∨
         (ff 13=9 ∨ (12≤ff 13 ∧ ff 13≤14)))) ∨
       (r 11=5 ∧ q 11=11 ∧ s 11=10 ∧ r 12=9 ∧ q 12=18 ∧ s 12=11 ∧
        v 11=2 ∧ backCarry u N 13=1 ∧ backCarry r N 13=0 ∧
        (d 13=9 ∨ (14≤d 13 ∧ d 13≤17)) ∧
        ((ff 13=0 ∨ (5≤ff 13 ∧ ff 13≤8)) ∨
         (ff 13=9 ∨ (14≤ff 13 ∧ ff 13≤17))))))
  have hAdm := NormalizationBridge.canonical_admissible
    (orbit 196 (t-3)) f W hf
  have hSeed :=
    P196.Direct196Nongrowth.HighSeventeenZeroActualGuard.actual_high_seventeen_double_zero_initial_growth
      t W f ht hf hRoom hPrefix hF7 hF8 hF9
  rcases hSeed with
    ⟨hRoom12,hFG,_hAG,_hEG,_hSeedA,_hSeedE,_hSeedD,
      _hA8,_hE8,_hA9,_hE9,_hFLow10,_hALow10,_hELow10⟩
  have hRoom21 : 21≤W :=
    fixed_zero_prefix_room ff W hAdm hRoom12 hPrefix hF7 hF9 hF10 hF11
  refine ⟨hRoom21,?_⟩
  intro hF12
  have hRoom25 : 25≤W :=
    fixed_eighteen_prefix_room ff W hAdm hRoom21 hF8 hF9 hF10 hF11 hF12
  rcases scalar_source_room W hRoom25 with ⟨hStrict,hD11Room⟩
  have hJoint :=
    P196.Direct196Nongrowth.HighSeventeenZeroActualJointContinuation.actual_high_seventeen_zero_joint_continuation
      t W f ht hf hRoom hPrefix hPal hF7 hF8 hF9 hF10 hF11
  rcases hJoint with
    ⟨_hSLow12,hD12,_hVLow11,_hGuard11,hAD,hFCases,hRows⟩
  have hFPorts : backCarry ff W 12=1 ∧ carry ff 13=1 := by
    rcases hFCases with hNine | hEighteen
    · exact False.elim (scalar_nine_eighteen_false (ff 12) hNine.1 hF12)
    · exact ⟨hEighteen.2.1,hEighteen.2.2⟩
  rcases hFPorts with ⟨hFBack12,hFLow13⟩
  have hDBounds : 9≤d 13 ∧ d 13≤17 := by
    rcases hRows with
      ⟨_hR,_hQ,_hS,_hRN,_hQN,_hSN,_hV,_hUB,_hRB,hRange,_hFRange⟩ |
      ⟨_hR,_hQ,_hS,_hRN,_hQN,_hSN,_hV,_hUB,_hRB,hRange,_hFRange⟩
    · exact scalar_A9_bounds (d 13) hRange
    · exact scalar_B_bounds (d 13) hRange
  have hFColumn := column_constraints ff W 13 hAdm hStrict
  have hFMap := growing_balance ff W 13 hAdm (by decide) hStrict hFG
  change a 13+10*(carry ff 14+backCarry ff W 12)=
    ff 13+ff 12+carry ff 13+backCarry ff W 13 at hFMap
  rw [hAD] at hFMap
  have hSourceCases :=
    scalar_eighteen_successor_cases (ff 13) (d 13)
      (carry ff 14) (backCarry ff W 13) (backCarry ff W 14)
      hFColumn.1 hFColumn.2.2.1 hFColumn.2.2.2.1 hFColumn.2.2.2.2.1
      (by simpa only [hFLow13] using hFColumn.2.2.2.2.2.1)
      (by simpa only [hFLow13] using hFColumn.2.2.2.2.2.2.1)
      hFColumn.2.2.2.2.2.2.2.1 hFColumn.2.2.2.2.2.2.2.2
      (by simpa only [hFBack12,hF12,hFLow13] using hFMap)
      hDBounds.1
  have hRelation :
      (ff 13≤8 ∧ d 13=ff 13+9) ∨ (9≤ff 13 ∧ d 13=ff 13) := by
    rcases hSourceCases with hSmall | hLarge
    · exact Or.inl ⟨hSmall.1,hSmall.2.1⟩
    · exact Or.inr ⟨hLarge.1,hLarge.2.1⟩
  rcases P196.Direct196Nongrowth.HighSeventeenZeroForwardGuard.high_seventeen_zero_full_frame
      ff W hAdm hRoom hPrefix hF7 hF8 with
    ⟨_hFrameSame,_hFrameFG,_hFrameAG,_hFrameEG,hDNG,hUNG,_hRNG,_hQG,
      _hA,_hE,hD,hU,hR,_hQ,_hS,_hV,_hSNG,_hVNG,_hNextVNG⟩
  have hRestrictions :=
    P196.Direct196Nongrowth.HighSeventeenZeroActualGuard.actual_high_seventeen_double_zero_restrictions
      t W f ht hf hRoom hPrefix hPal hF7 hF8 hF9
  rcases hRestrictions with
    ⟨_hRestrictedSame,_hRestrictedS,_hRestrictedSNG,_hRestrictedVNG,_hRestrictedNNG,
      _hF10Cases,_hD10,hD11Small,_hS9,_hS10⟩
  have hDLow11Bit := carry_bounded d N hD.2.2.1 11 hD11Room
  have hDLow12 : carry d 12=0 := by
    change (d 11+carry d 11)/10=0
    exact scalar_small_low (d 11) (carry d 11) hD11Small hDLow11Bit
  have hDLow13 : carry d 13=0 := by
    change (d 12+carry d 12)/10=0
    rw [hD12,hDLow12]
  have hNot25 : W≠25 := by
    intro hW
    have hFFSym : ff 11=ff 13 := by
      have hs := hAdm.2.2.2.1 11 (by simpa only [hW] using (show 11<25 by decide))
      simpa only [hW] using hs
    have hFF13 : ff 13=0 := hFFSym.symm.trans hF11
    have hD13 : d 13=9 :=
      scalar_source_zero (ff 13) (d 13) hFF13 hRelation
    have hN : N=28 := by simp only [N,hW]
    have hBoth :=
      central_nine_two_nongrowth_bits d u r
        (by simpa only [hN] using hD)
        (by simpa only [hN] using hU)
        (by simpa only [hN] using hR)
        (by simpa only [hN] using hDNG)
        (by simpa only [hN] using hUNG)
        (by
          intro j _hj
          change nextColumns d 28 j=nextColumns d N j
          rw [hN])
        (by
          intro j _hj
          change nextColumns u 28 j=nextColumns u N j
          rw [hN])
        hD13 hDLow13
    have hBothN : backCarry u N 13=1 ∧ backCarry r N 13=1 := by
      simpa only [hN] using hBoth
    rcases hRows with
      ⟨_hRi,_hQi,_hSi,_hRN,_hQN,_hSN,_hVi,hUB,_hRB,_hRange,_hFRange⟩ |
      ⟨_hRi,_hQi,_hSi,_hRN,_hQN,_hSN,_hVi,_hUB,hRB,_hRange,_hFRange⟩
    · exact Nat.zero_ne_one (hUB.symm.trans hBothN.1)
    · exact Nat.zero_ne_one (hRB.symm.trans hBothN.2)
  have hNot26 : W≠26 := by
    intro hW
    have hFFSym : ff 12=ff 13 := by
      have hs := hAdm.2.2.2.1 12 (by simpa only [hW] using (show 12<26 by decide))
      simpa only [hW] using hs
    have hFF13 : ff 13=18 := hFFSym.symm.trans hF12
    have hD18 : d 13=18 :=
      scalar_source_eighteen (ff 13) (d 13) hFF13 hRelation
    exact scalar_eighteen_upper_false (d 13) hD18 hDBounds.2
  have hRoom27 : 27≤W := scalar_after_two_boundaries W hRoom25 hNot25 hNot26
  refine ⟨hRoom27,hStrict,hAD,hFBack12,hFLow13,hSourceCases,?_⟩
  rcases hRows with
    ⟨hRi,hQi,hSi,hRN,hQN,hSN,hVi,hUB,hRB,hRange,_hOldFRange⟩ |
    ⟨hRi,hQi,hSi,hRN,hQN,hSN,hVi,hUB,hRB,hRange,_hOldFRange⟩
  · exact Or.inl ⟨hRi,hQi,hSi,hRN,hQN,hSN,hVi,hUB,hRB,hRange,
      scalar_A9_source_range (ff 13) (d 13) hRelation hRange⟩
  · exact Or.inr ⟨hRi,hQi,hSi,hRN,hQN,hSN,hVi,hUB,hRB,hRange,
      scalar_B_source_range (ff 13) (d 13) hRelation hRange⟩

#print axioms actual_high_seventeen_zero_eighteen_width_and_successor

end P196.Direct196Nongrowth.HighSeventeenZeroActualEighteenWidth
