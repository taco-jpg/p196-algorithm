import P196.UniformCapGluing.RightPeriodSplit
import P196.UniformCapGluing.RightInteriorCoherence
import P196.N152CarrySeparation.NeutralEvenBarrier

/-!
SOURCE ONLY, UNCOMPILED.

Two actual zero reverse exits through the aligned phase31 suffix cannot
be followed by another zero through the shifted phase32 suffix. The
generic obstruction uses only the first source coefficient (or the empty
source boundary), rather than a finite state search or an arbitrary port.

The physical endpoint starts from actual phase31 prefix [8,11,14,9].
It retains the original Right228 rotation-zero interface, independent
widths at least four, actual zero high inlets at phases31,32,33, and both
target borders4 and5. It excludes one higher-column carry case only.
It does not assert a whole-cap contradiction or a phase30 realization.
-/
namespace N76RightPhaseThirtyOneThreeZeroCut
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge N76RightInteriorCoherence
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/-- A zero source reverse exit makes the first aligned output positive.
If that aligned word also has reverse exit zero, its first coefficient
is at most nine; the next shifted boundary9 then makes a zero exit
impossible. The empty word is excluded by the positive final boundary. -/
theorem aligned_zero_shifted_nine_impossible (A : List Nat) (L : Nat)
    (hL : 1≤L)
    (ha : exitCarry A.reverse 0=0)
    (hb : exitCarry (aligned A 1 0).reverse 0=0)
    (hz : exitCarry (window (aligned A 1 0) 0 0 [L] [9] []).reverse 0=0) :
    False := by
  cases A with
  | nil =>
    simp [N152CarrySeparation.NeutralRunInverse.aligned,window,digits,exitCarry] at hz
    omega
  | cons q A =>
    rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at ha
    rw [aligned_cons] at hb hz
    let b : Nat := (q+1)%10+(q+exitCarry A.reverse 0)%10
    let B : List Nat := aligned A ((q+1)/10) 0
    change exitCarry (b::B).reverse 0=0 at hb
    change exitCarry (window (b::B) 0 0 [L] [9] []).reverse 0=0 at hz
    rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at hb
    rw [N152CarrySeparation.NeutralEvenBarrier.window_cons,
      N152CarrySeparation.TerminalPrefixProduct.high_cons] at hz
    simp only [Nat.add_zero] at hz
    have qsum : q+exitCarry A.reverse 0<10 := by omega
    have qbound : q≤9 := by omega
    have positive : 1≤b := by
      dsimp only [b]
      rw [Nat.mod_eq_of_lt qsum]
      by_cases last : q=9
      · subst q
        have tailzero : exitCarry A.reverse 0=0 := by omega
        simpa only [tailzero,Nat.reduceAdd,Nat.reduceMod]
          using (by decide : 1≤9)
      · have firstsmall : q+1<10 := by omega
        rw [Nat.mod_eq_of_lt firstsmall]
        omega
    have bbound : b<10 := by omega
    rw [Nat.mod_eq_of_lt bbound] at hz
    omega

/- Structural list boundary identity; no carry assumption is introduced. -/
private theorem append_singleton_prefix_eq (P : List Nat) :
    ∀ (Q : List Nat) (a b : Nat), P++[a]=Q++[b] → P=Q := by
  induction P with
  | nil =>
    intro Q a b h
    cases Q with
    | nil => rfl
    | cons q Q =>
      have hn := congrArg List.length h
      simp only [List.length_append,List.length_cons,List.length_nil] at hn
      omega
  | cons p P ih =>
    intro Q a b h
    cases Q with
    | nil =>
      have hn := congrArg List.length h
      simp only [List.length_append,List.length_cons,List.length_nil] at hn
      omega
    | cons q Q =>
      have hc : p::(P++[a])=q::(Q++[b]) := h
      have heads := (List.cons.inj hc).1
      have tails := ih Q a b (List.cons.inj hc).2
      rw [heads,tails]

/- Exact list-split support from the pending Column14 adapter;
   this private reuse has no new mathematical credit. -/
private theorem split_four (V : List Nat) (hv : 4≤V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::coeff V 3::V.drop 4 := by
  match V with
  | a::b::c::d::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv
  | [_,_,_] => simp at hv

private theorem phase31_alignment (A : List Nat) (L : Nat)
    (zero : exitCarry A.reverse 0=0) :
    window (4::4::8::11::14::9::A) 0 0 [L] [] [2] =
      [8,8,17,3,9,9]++aligned A 1 0++[L+2] := by
  rw [odd_window]
  simp only [aligned_cons,
    N152CarrySeparation.TerminalPrefixProduct.high_cons,zero,
    Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,
    List.zipWith,
    List.cons_append,List.nil_append]

private theorem phase32_drop_six (B : List Nat) (L : Nat)
    (zero : exitCarry B.reverse 0=0) :
    (window (8::8::17::3::9::9::B) 0 0 [L] [8] []).drop 6 =
      window B 0 0 [L] [9] [] := by
  simp only [N152CarrySeparation.NeutralEvenBarrier.window_cons,
    List.drop_succ_cons,List.drop_zero,
    N152CarrySeparation.TerminalPrefixProduct.high_cons,zero,
    Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero]

/-- The original phase31 prefix [8,11,14,9] cannot have actual reverse
drop-four exit zero at all of phases31,32,33. Both complete physical
edges and their real target borders are used; the three suffixes are
computed from the same Right228 rows. -/
theorem right228_phase31_prefix811149_no_three_zero
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (a31 : coeff (R 31) 0=8) (b31 : coeff (R 31) 1=11)
    (c31 : coeff (R 31) 2=14) (d31 : coeff (R 31) 3=9)
    (e31 : exitCarry ((R 31).drop 4).reverse (tableFrame 31).highIn=0)
    (e32 : exitCarry ((R 32).drop 4).reverse (tableFrame 32).highIn=0)
    (e33 : exitCarry ((R 33).drop 4).reverse (tableFrame 33).highIn=0) :
    False := by
  let A : List Nat := (R 31).drop 4
  let B : List Nat := (R 32).drop 4
  let C : List Nat := (R 33).drop 4
  have row31 := split_four (R 31) (hw (31 : Fin 228))
  rw [a31,b31,c31,d31] at row31
  change R 31=8::11::14::9::A at row31
  have row32 : R 32=coeff (R 32) 0::coeff (R 32) 1::
      coeff (R 32) 2::coeff (R 32) 3::B :=
    split_four (R 32) (hw (32 : Fin 228))
  have row33 : R 33=coeff (R 33) 0::coeff (R 33) 1::
      coeff (R 33) 2::coeff (R 33) 3::C :=
    split_four (R 33) (hw (33 : Fin 228))
  have zeroA : exitCarry A.reverse 0=0 := e31
  have zeroB : exitCarry B.reverse 0=0 := e32
  have zeroC : exitCarry C.reverse 0=0 := e33

  have edge31 := h 31 (by decide)
  change Accept (rightFrame (tableFrame 31) 0 4 8)
    ([4,4]++R 31) ([8,8]++R 32) at edge31
  rw [row31] at edge31
  let L31 : Nat := if exitCarry (4::4::8::11::14::9::A) 0=0 then 2 else 3
  have window31 :
      window (4::4::8::11::14::9::A) 0 0 [L31] [] [2] =
        ([8,8]++R 32)++[4] := by
    have whole := edge31.2.2.1
    change window (4::4::8::11::14::9::A) 0 0
      (if exitCarry (4::4::8::11::14::9::A) 0=0 then [2] else [3])
      (if exitCarry (4::4::8::11::14::9::A).reverse 0=0 then [] else [])
      (if exitCarry (4::4::8::11::14::9::A) 0=0 then [2] else [2]) =
        []++([8,8]++R 32)++[4] at whole
    by_cases hl : exitCarry (4::4::8::11::14::9::A) 0=0 <;>
      by_cases hg : exitCarry (4::4::8::11::14::9::A).reverse 0=0
    all_goals simpa only [L31,hl,hg,if_pos,if_neg,List.nil_append] using whole
  rw [phase31_alignment A L31 zeroA,row32] at window31
  simp only [List.cons_append,List.nil_append] at window31
  have tail0 := (List.cons.inj window31).2
  have tail1 := (List.cons.inj tail0).2
  have first32 := (List.cons.inj tail1).1
  have tail2 := (List.cons.inj tail1).2
  have second32 := (List.cons.inj tail2).1
  have tail3 := (List.cons.inj tail2).2
  have third32 := (List.cons.inj tail3).1
  have tail4 := (List.cons.inj tail3).2
  have fourth32 := (List.cons.inj tail4).1
  have boundary := (List.cons.inj tail4).2
  have alignedA : aligned A 1 0=B :=
    append_singleton_prefix_eq (aligned A 1 0) B (L31+2) 4 boundary
  have exact32 : R 32=17::3::9::9::B := by
    calc
      R 32=coeff (R 32) 0::coeff (R 32) 1::
          coeff (R 32) 2::coeff (R 32) 3::B := row32
      _=17::3::9::9::B := by
        rw [←first32,←second32,←third32,←fourth32]

  have edge32 := h 32 (by decide)
  change Accept (rightFrame (tableFrame 32) 0 8 16)
    ([8,8]++R 32) ([16,16]++R 33) at edge32
  rw [exact32] at edge32
  let L32 : Nat := if exitCarry (8::8::17::3::9::9::B) 0=0 then 4 else 5
  have positiveL32 : 1≤L32 := by dsimp [L32]; split <;> omega
  have window32 :
      window (8::8::17::3::9::9::B) 0 0 [L32] [8] [] =
        ([16,16]++R 33)++[5] := by
    have whole := edge32.2.2.1
    change window (8::8::17::3::9::9::B) 0 0
      (if exitCarry (8::8::17::3::9::9::B) 0=0 then [4] else [5])
      (if exitCarry (8::8::17::3::9::9::B).reverse 0=0 then [8] else [8])
      (if exitCarry (8::8::17::3::9::9::B) 0=0 then [] else []) =
        []++([16,16]++R 33)++[5] at whole
    by_cases hl : exitCarry (8::8::17::3::9::9::B) 0=0 <;>
      by_cases hg : exitCarry (8::8::17::3::9::9::B).reverse 0=0
    all_goals simpa only [L32,hl,hg,if_pos,if_neg,List.nil_append] using whole
  have suffix32 := congrArg (fun W : List Nat => W.drop 6) window32
  change (window (8::8::17::3::9::9::B) 0 0 [L32] [8] []).drop 6 =
    (([16,16]++R 33)++[5]).drop 6 at suffix32
  rw [phase32_drop_six B L32 zeroB,row33] at suffix32
  simp only [List.cons_append,List.nil_append,List.drop_succ_cons,List.drop_zero]
    at suffix32
  have aligned_zero : exitCarry (aligned A 1 0).reverse 0=0 := by
    rw [alignedA]
    exact zeroB
  have shifted_zero :
      exitCarry (window (aligned A 1 0) 0 0 [L32] [9] []).reverse 0=0 := by
    rw [alignedA,suffix32]
    simpa [List.reverse_append,exit_append,exitCarry] using zeroC
  exact aligned_zero_shifted_nine_impossible A L32 positiveL32
    zeroA aligned_zero shifted_zero

end N76RightPhaseThirtyOneThreeZeroCut
#print axioms N76RightPhaseThirtyOneThreeZeroCut.aligned_zero_shifted_nine_impossible
#print axioms N76RightPhaseThirtyOneThreeZeroCut.right228_phase31_prefix811149_no_three_zero
