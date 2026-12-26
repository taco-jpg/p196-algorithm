import P196.UniformCapGluing.RightPhaseSixtyOnePrefix26ThirdCut

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
The original moving60 projection sends phase60 [2,0,6,14] to
phase61 [2,6,11], and [2,0,6,9] with actual drop-four exit1
to [2,6,16]. Both use the exact original suffix and are excluded
by the pending phase61 third11/16 theorem.
Independent width-four lower bounds are retained; no width is fixed.
Copied support declarations receive zero repeated mathematical credit.
-/
namespace N76RightPhaseSixtyPrefix206FourthCut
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

private theorem split_four (V : List Nat) (hv : 4≤V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::coeff V 3::V.drop 4 := by
  match V with
  | a::b::c::d::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv
  | [_,_,_] => simp at hv

theorem right228_phase60_prefix206_fourth_carry_restrictions
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (a60 : coeff (R 60) 0=2) (b60 : coeff (R 60) 1=0)
    (c60 : coeff (R 60) 2=6) :
    coeff (R 60) 3≠14 ∧
    (coeff (R 60) 3=9 →
      exitCarry ((R 60).drop 4).reverse (tableFrame 60).highIn=0) := by
  let D : Nat := coeff (R 60) 3
  let T : List Nat := (R 60).drop 4
  let E : Nat := exitCarry T.reverse (tableFrame 60).highIn
  let C61 : Nat := coeff (R 61) 2
  change D≠14 ∧ (D=9 → E=0)
  have he : E≤1 := actual_suffix_bound R h (60 : Fin 228) 4
  have row60 := split_four (R 60) (hw (60 : Fin 228))
  rw [a60,b60,c60] at row60
  change R 60=2::0::6::D::T at row60
  have hd : D≤18 := (h 60 (by decide)).1 D (by rw [row60]; simp)
  have middle : (D+E)/10≤1 := by omega
  have outer : (6+(D+E)/10)/10=0 := by omega
  have edge60 := h 60 (by decide)
  change Accept (rightFrame (tableFrame 60) 0 2 4)
    ([2,2]++R 60) ([4,4]++R 61) at edge60
  rw [row60] at edge60
  have target61 : 4<([4,4]++R (61 : Nat)).length := by
    have width : 4≤(R (61 : Nat)).length := hw (61 : Fin 228)
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega

  have first61 := actual_high_value (tableFrame 60) [2,2] (6::D::T)
    ([4,4]++R 61) 2 0 0 2 4 2 rfl rfl (by omega) edge60
  rw [reverse_exit,reverse_exit] at first61
  change highPairValue 2 0 0 ((6+(D+E)/10)/10)=coeff (R 61) 0 at first61
  have a61 : coeff (R 61) 0=2 := by
    simpa only [outer,highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using first61.symm
  have second61 := actual_high_value (tableFrame 60) [2,2,2] (D::T)
    ([4,4]++R 61) 0 6 0 2 4 3 rfl rfl (by omega) edge60
  rw [reverse_exit] at second61
  change highPairValue 0 6 0 ((D+E)/10)=coeff (R 61) 1 at second61
  have b61 : coeff (R 61) 1=6 := by
    simpa only [highPairValue,outer,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using second61.symm
  have third61 := actual_high_value (tableFrame 60) [2,2,2,0] T
    ([4,4]++R 61) 6 D 0 2 4 4 rfl rfl target61 edge60
  change highPairValue 6 D 0 E=C61 at third61
  have hw3 (p : Fin 228) : 3≤(R p).length :=
    Nat.le_trans (by decide : 3≤4) (hw p)
  have forbidden (bad : D=14 ∨ (D=9 ∧ E=1)) : False := by
    have thirdCases : C61=11 ∨ C61=16 := by
      rcases bad with fourteen|nine
      · have q14 : (14+E)/10=1 := by omega
        left
        simpa only [highPairValue,fourteen,q14,Nat.reduceAdd,
          Nat.reduceDiv,Nat.reduceMod] using third61.symm
      · right
        simpa only [highPairValue,nine.1,nine.2,Nat.reduceAdd,
          Nat.reduceDiv,Nat.reduceMod] using third61.symm
    exact N76RightPhaseSixtyOnePrefix26ThirdCut.right228_phase61_prefix26_third_eleven_sixteen_impossible
      R h hw3 a61 b61 thirdCases
  constructor
  · intro fourteen
    exact forbidden (Or.inl fourteen)
  · intro nine
    have casesE : E=0 ∨ E=1 := by omega
    rcases casesE with zero|one
    · exact zero
    · exact False.elim (forbidden (Or.inr ⟨nine,one⟩))

end N76RightPhaseSixtyPrefix206FourthCut

#print axioms N76RightPhaseSixtyPrefix206FourthCut.right228_phase60_prefix206_fourth_carry_restrictions
