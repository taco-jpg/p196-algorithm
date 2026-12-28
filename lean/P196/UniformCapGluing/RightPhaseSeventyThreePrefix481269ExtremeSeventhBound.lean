import P196.UniformCapGluing.RightPhaseSeventyThreePrefix481269SixthSeventyEightFourteenBound
import P196.UniformCapGluing.RightPhaseSeventyFourPrefix817414912SeventhBound

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
The exact original73 branch with sixth78=14 supplies the actual74
six-cell prefix and the actual75/76 reverse exits required by the
seventh/eighth core. Both width increases occur at original75 high
inlet0. Original76 high inlet1 is retained and is not used for a
nonempty-suffix inference. The already reviewed lower-column transport,
fixed original73 prefix projection, and copied supports receive zero
repeated mathematical credit. This source is outside the fixed34 input.
-/
namespace N76RightPhaseSeventyThreePrefix481269ExtremeSeventhBound
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge N76RightInteriorCoherence
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

private theorem reverse_exit (a : Nat) (T : List Nat) (h : Nat) :
    exitCarry (a::T).reverse h=(a+exitCarry T.reverse h)/10 := by
  rw [List.reverse_cons,exit_append]
  rfl

private theorem split_six (V : List Nat) (hv : 6≤V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::coeff V 3::coeff V 4::coeff V 5::V.drop 6 := by
  match V with
  | a::b::c::d::e::f::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv
  | [_,_,_] => simp at hv
  | [_,_,_,_] => simp at hv
  | [_,_,_,_,_] => simp at hv

private theorem phase73_prefix_six_of_window
    (T Z : List Nat) (L : Nat) (hz : 6≤Z.length)
    (zeroI : exitCarry T.reverse 0=0)
    (whole : window (4::4::4::8::12::6::9::16::T) 0 0 [L] [] [5] =
      ([8,8]++Z)++[10]) :
    coeff Z 0=8 ∧ coeff Z 1=17 ∧ coeff Z 2=4 ∧
      coeff Z 3=14 ∧ coeff Z 4=9 ∧ coeff Z 5=12 := by
  have prefixEq :
      (window (4::4::4::8::12::6::9::16::T) 0 0 [L] [] [5]).take 8 =
        [8,8,8,17,4,14,9,12] := by
    rw [odd_window]
    simp only [aligned_cons,reverse_exit,zeroI,List.cons_append,
      List.take_succ_cons,List.take_zero,Nat.add_zero,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
  have take :
      (window (4::4::4::8::12::6::9::16::T) 0 0 [L] [] [5]).take 8 =
        (([8,8]++Z)++[10]).take 8 :=
    congrArg (fun W : List Nat => W.take 8) whole
  rw [prefixEq,split_six Z hz] at take
  simpa only [List.cons_append,List.nil_append,List.take_succ_cons,
    List.take_zero,List.cons.injEq,and_true,true_and] using take.symm

theorem right228_phase73_prefix481269_extreme_seventh_bound
    (R : Nat → List Nat) (h : Right228 R 0)
    (a73 : coeff (R 73) 0=4) (b73 : coeff (R 73) 1=8)
    (c73 : coeff (R 73) 2=12) (d73 : coeff (R 73) 3=6)
    (f73 : coeff (R 73) 4=9)
    (oneG73 : exitCarry ((R 73).drop 5).reverse (tableFrame 73).highIn=1)
    (oneG74 : exitCarry ((R 74).drop 5).reverse (tableFrame 74).highIn=1)
    (zeroG75 : exitCarry ((R 75).drop 5).reverse (tableFrame 75).highIn=0)
    (x78 : coeff (R 78) 5=14) :
  let Y := fun t : Nat => coeff (R t) 6
  let Z := fun t : Nat => coeff (R t) 7
  let I := fun t : Nat =>
    exitCarry ((R t).drop 6).reverse (tableFrame (t%76)).highIn
  let J := fun t : Nat =>
    exitCarry ((R t).drop 7).reverse (tableFrame (t%76)).highIn
  let K := fun t : Nat =>
    exitCarry ((R t).drop 8).reverse (tableFrame (t%76)).highIn
  (∀ p : Fin 228,8≤(R p).length) ∧ I 77=0 ∧
    Y 75=9 ∧ J 75=1 ∧
    ((Y 74=6 ∧ I 74=0) ∨ (Y 74=15 ∧ I 74=1)) ∧
    Z 75≤16 ∧ 9≤Y 76 ∧ Y 76≤13 ∧
    ((Z 75=9 ∧ K 75=1 ∧ Y 76=9) ∨
     (Z 75=14 ∧ K 75=1 ∧ Y 76=9) ∨
     (15≤Z 75 ∧ Z 75≤16 ∧ Y 76+20=2*Z 75+K 75 ∧
       10≤Y 76 ∧ Y 76≤13)) := by
  obtain ⟨hw6,_bound77,_lower78,_upper78,_g78,_g79,_g81,_e83,
      _a84,_b84,_c84,_d84,large78⟩ :=
    N76RightPhaseSeventyThreePrefix481269SixthSeventyEightFourteenBound.right228_phase73_prefix481269_sixth78_le_fourteen
      R h a73 b73 c73 d73 f73 oneG73 oneG74 zeroG75
  have hlarge : 14≤coeff (R 78) 5 := by
    simpa only [x78] using (Nat.le_refl 14)
  obtain ⟨x73,i73,_x74,_x75,i75,_f76,_e76,x76,i76,_x77,_x78,i77⟩ :=
    large78 hlarge
  change coeff (R 73) 5=16 at x73
  change exitCarry ((R 73).drop 6).reverse 0=0 at i73
  have row73 := split_six (R 73) (hw6 (73 : Fin 228))
  rw [a73,b73,c73,d73,f73,x73] at row73
  have edge73 := h 73 (by decide)
  change Accept (rightFrame (tableFrame 73) 0 4 8)
    ([4,4]++R 73) ([8,8]++R 74) at edge73
  rw [row73] at edge73
  let T : List Nat := (R 73).drop 6
  let L : Nat := if exitCarry (4::4::4::8::12::6::9::16::T) 0=0 then 5 else 6
  have whole73 :
      window (4::4::4::8::12::6::9::16::T) 0 0 [L] [] [5] =
        ([8,8]++R 74)++[10] := by
    have whole := edge73.2.2.1
    change window (4::4::4::8::12::6::9::16::T) 0 0
      (if exitCarry (4::4::4::8::12::6::9::16::T) 0=0 then [5] else [6])
      (if exitCarry (4::4::4::8::12::6::9::16::T).reverse 0=0 then [] else [])
      (if exitCarry (4::4::4::8::12::6::9::16::T) 0=0 then [5] else [5]) =
        []++([8,8]++R 74)++[10] at whole
    by_cases hl : exitCarry (4::4::4::8::12::6::9::16::T) 0=0 <;>
      by_cases hi : exitCarry (4::4::4::8::12::6::9::16::T).reverse 0=0
    all_goals simpa only [L,hl,hi,if_pos,if_neg,List.nil_append] using whole
  obtain ⟨a74,b74,c74,d74,f74,x74⟩ :=
    phase73_prefix_six_of_window T (R 74) L (hw6 (74 : Fin 228)) i73 whole73
  obtain ⟨hw8,y75,j75,selected74,z75b,y76lo,y76hi,lastcases⟩ :=
    N76RightPhaseSeventyFourPrefix817414912SeventhBound.right228_phase74_prefix817414912_extreme_seventh_bound
      R h hw6 a74 b74 c74 d74 f74 x74 i75 x76 i76
  exact ⟨hw8,i77,y75,j75,selected74,z75b,y76lo,y76hi,lastcases⟩

end N76RightPhaseSeventyThreePrefix481269ExtremeSeventhBound
#print axioms N76RightPhaseSeventyThreePrefix481269ExtremeSeventhBound.right228_phase73_prefix481269_extreme_seventh_bound
