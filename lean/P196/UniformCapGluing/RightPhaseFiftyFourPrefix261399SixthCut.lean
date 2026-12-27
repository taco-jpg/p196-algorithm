import P196.UniformCapGluing.RightPhaseFiftyFivePrefix481039SixthCarry

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
The original54 prefix[2,6,13,9,9] cannot feed the correlated original55
prefix[4,8,10,3,9] with actual G55=G57=0 and G59=1.
The existing phase55 sixth strip gives X55=4. The two adjacent original
high54 projections instead force G54=0 and then X55>=9.
All six copied supports and the imported strip receive zero repeated credit.
-/
namespace N76RightPhaseFiftyFourPrefix261399SixthCut
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformCapPrefixGraph N76RightInteriorCoherence
open N76RightSpatialFifthCoherence N76RightHighPairProjection
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

private theorem reverse_exit (a : Nat) (T : List Nat) (h : Nat) :
    exitCarry (a::T).reverse h=(a+exitCarry T.reverse h)/10 := by
  rw [List.reverse_cons,exit_append]
  rfl


private theorem actual_high_value
    (f : CapFrame) (P T Z : List Nat) (a q l d v n : Nat)
    (hH : f.highLeft0.length=1)
    (hn : P.length+1=f.targetLeft.length+n) (hz : n<Z.length)
    (hcap : Accept (rightFrame f l d v) (P++a::q::T) Z) :
    highPairValue a q (exitCarry P l) (exitCarry T.reverse f.highIn)=coeff Z n := by
  have he := accepted_shifted_coefficient f P T Z a q l d v
    f.targetLeft.length n hH rfl hn hz hcap
  rw [reverse_exit] at he
  exact he


private theorem actual_suffix_bound
    (R : Nat → List Nat) (h : Right228 R 0) (t : Fin 228) (j : Nat) :
    exitCarry ((R t).drop j).reverse (tableFrame (t.val%76)).highIn≤1 := by
  have hb : bounded ((R t).drop j).reverse := by
    intro x hx
    have hm : x∈R t := List.mem_of_mem_drop (List.mem_reverse.mp hx)
    exact (h t t.isLt).1 x (by simp [hm])
  exact exit_bound _ _
    (table_shape _ (Nat.mod_lt _ (by decide))).highIn hb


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


private theorem padded_six_bound
    (u : Nat) (V : List Nat) (hw : 6≤V.length) :
    7<([u,u]++V).length := by
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega


private theorem sixth_exit (V : List Nat) (hv : 6≤V.length) (hi : Nat) :
    exitCarry (V.drop 5).reverse hi=
      (coeff V 5+exitCarry (V.drop 6).reverse hi)/10 := by
  have suffix : V.drop 5=coeff V 5::V.drop 6 := by
    rw [split_six V hv]
    rfl
  rw [suffix,reverse_exit]


theorem right228_phase54_prefix261399_next481039_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (a54 : coeff (R 54) 0=2) (b54 : coeff (R 54) 1=6)
    (c54 : coeff (R 54) 2=13) (d54 : coeff (R 54) 3=9)
    (f54 : coeff (R 54) 4=9)
    (a55 : coeff (R 55) 0=4) (b55 : coeff (R 55) 1=8)
    (c55 : coeff (R 55) 2=10) (d55 : coeff (R 55) 3=3)
    (f55 : coeff (R 55) 4=9)
    (zero55 : exitCarry ((R 55).drop 5).reverse (tableFrame 55).highIn=0)
    (zero57 : exitCarry ((R 57).drop 5).reverse (tableFrame 57).highIn=0)
    (one59 : exitCarry ((R 59).drop 5).reverse (tableFrame 59).highIn=1) :
    False := by
  rcases N76RightPhaseFiftyFivePrefix481039SixthCarry.right228_phase55_prefix481039_sixth_carry_strip
      R h a55 b55 c55 d55 f55 zero55 zero57 one59 with
    ⟨hw6,x55four,_remaining⟩
  change coeff (R (55 : Nat)) 5=4 at x55four
  let X : Nat := coeff (R 54) 5
  let G : Nat := exitCarry ((R 54).drop 5).reverse (tableFrame 54).highIn
  let H : Nat := exitCarry ((R 54).drop 6).reverse (tableFrame 54).highIn
  have boundG : G≤1 := actual_suffix_bound R h (54 : Fin 228) 5
  have rel : G=(X+H)/10 :=
    sixth_exit (R 54) (hw6 (54 : Fin 228)) (tableFrame 54).highIn
  have target : 7<([4,4]++R (55 : Nat)).length :=
    padded_six_bound 4 (R 55) (hw6 (55 : Fin 228))
  have row54 := split_six (R 54) (hw6 (54 : Fin 228))
  rw [a54,b54,c54,d54,f54] at row54
  change R 54=2::6::13::9::9::X::(R 54).drop 6 at row54
  have edge54 := h 54 (by decide)
  change Accept (rightFrame (tableFrame 54) 0 2 4)
    ([2,2]++R 54) ([4,4]++R 55) at edge54
  rw [row54] at edge54
  have fifth55 := actual_high_value (tableFrame 54) [2,2,2,6,13]
    (X::(R 54).drop 6) ([4,4]++R 55) 9 9 0 2 4 6 rfl rfl
    (by omega) edge54
  rw [reverse_exit] at fifth55
  change highPairValue 9 9 1 ((X+H)/10)=coeff (R 55) 4 at fifth55
  rw [←rel,f55] at fifth55
  have zeroG : G=0 := by
    have casesG : G=0 ∨ G=1 := by omega
    rcases casesG with zero|one
    · exact zero
    · have bad := fifth55
      rw [one] at bad
      simp only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at bad
      omega
  have sixth55 := actual_high_value (tableFrame 54) [2,2,2,6,13,9]
    ((R 54).drop 6) ([4,4]++R 55) 9 X 0 2 4 7 rfl rfl target edge54
  change highPairValue 9 X 1 H=coeff (R 55) 5 at sixth55
  rw [x55four] at sixth55
  simp only [highPairValue,Nat.reduceAdd,Nat.reduceDiv] at sixth55
  rw [←rel,zeroG] at sixth55
  simp only [Nat.reduceAdd,Nat.reduceMod] at sixth55
  omega

end N76RightPhaseFiftyFourPrefix261399SixthCut

#print axioms N76RightPhaseFiftyFourPrefix261399SixthCut.right228_phase54_prefix261399_next481039_impossible
