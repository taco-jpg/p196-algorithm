import P196.UniformCapGluing.RightPhaseEightyFivePrefix44691418SeventhLower
import P196.UniformCapGluing.RightPhaseNinetyThreePrefix1616Third1415Cut

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
Original86 prefix [8,8,13,9,9,18] is impossible with global width7.
Seven actual coefficients are retained through91; the original moving91
edge shortens the prefix to six and forces original92 prefix [8,8,6].
The existing original92 third6/7 cut closes the branch, with zero repeated
classification credit. The original85 prefix [4,4,6,9,14,18] supplies
width7 and the actual drop6 reverse carry1, so its exclusion has no width
premise. Every omitted suffix and original frame highIn is retained by
the exact shortened-prefix API. No independent choice of actual carries,
clock reset, diagnostic producer, or new rank certificate is assumed.
-/
namespace N76RightPhaseEightyFivePrefix44691418Cut
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformCapPrefixGraph N76RightInteriorCoherence
open N76RightSpatialFifthCoherence N76RightLowJointProjection N76RightLowPairProjection
open N76RightPrefixWindow N76RightVariablePrefixWindow
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 16000000

private theorem reverse_exit (a : Nat) (T : List Nat) (h : Nat) :
    exitCarry (a::T).reverse h=(a+exitCarry T.reverse h)/10 := by
  rw [List.reverse_cons,exit_append]
  rfl

private theorem actual_low_value
    (f : CapFrame) (P T Z : List Nat) (a q l d v n : Nat)
    (hH : f.highLeft0.length=0)
    (hn : P.length=f.targetLeft.length+n) (hz : n+1<Z.length)
    (hcap : Accept (rightFrame f l d v) (P++a::q::T) Z) :
    lowJointValue a q (exitCarry P l) (exitCarry T.reverse f.highIn)=
      (coeff Z n,coeff Z (n+1)) := by
  obtain ⟨hu,hv⟩ := accepted_aligned_pair f P T Z a q l d v
    f.targetLeft.length n hH rfl hn hz hcap
  rw [reverse_exit] at hu
  apply Prod.ext
  · exact hu
  · exact hv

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

private theorem padded_six_bound (u : Nat) (V : List Nat) (hw : 6≤V.length) :
    7<([u,u]++V).length := by
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

private theorem take_six (V : List Nat) (hv : 6≤V.length) :
    V.take 6=[coeff V 0,coeff V 1,coeff V 2,coeff V 3,coeff V 4,coeff V 5] := by
  match V with
  | a::b::c::d::e::f::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv
  | [_,_,_] => simp at hv
  | [_,_,_,_] => simp at hv
  | [_,_,_,_,_] => simp at hv

private theorem take_seven (V : List Nat) (hv : 7≤V.length) :
    V.take 7=[coeff V 0,coeff V 1,coeff V 2,coeff V 3,coeff V 4,coeff V 5,coeff V 6] := by
  match V with
  | a::b::c::d::e::f::g::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv
  | [_,_,_] => simp at hv
  | [_,_,_,_] => simp at hv
  | [_,_,_,_,_] => simp at hv
  | [_,_,_,_,_,_] => simp at hv

private theorem bounded_coeff (V : List Nat) (hV : bounded V) (n : Nat) :
    coeff V n≤18 := by
  unfold coeff
  cases hd : V.drop n with
  | nil => simp
  | cons a T =>
      have hm : a∈V := List.mem_of_mem_drop (by rw [hd]; simp)
      exact hV a hm

private def states86 : List (List Nat) :=
  [[8,8,13,9,9,18,0],[8,8,13,9,9,18,1],[8,8,13,9,9,18,2],[8,8,13,9,9,18,3],[8,8,13,9,9,18,4],[8,8,13,9,9,18,5],[8,8,13,9,9,18,6],[8,8,13,9,9,18,7],[8,8,13,9,9,18,8],[8,8,13,9,9,18,9],[8,8,13,9,9,18,10],[8,8,13,9,9,18,11],[8,8,13,9,9,18,12],[8,8,13,9,9,18,13],[8,8,13,9,9,18,14],[8,8,13,9,9,18,15],[8,8,13,9,9,18,16],[8,8,13,9,9,18,17],[8,8,13,9,9,18,18]]

private def states87 : List (List Nat) :=
  [[16,16,12,4,0,9,9],[16,16,12,4,0,9,10],[16,16,12,4,0,9,11],[16,16,12,4,0,9,12],[16,16,12,4,0,9,13],[16,16,12,4,0,9,14],[16,16,12,4,0,9,15],[16,16,12,4,0,9,16],[16,16,12,4,0,9,17],[16,16,12,4,0,9,8],[16,16,12,4,0,9,18]]

private def states88 : List (List Nat) :=
  [[14,14,5,9,0,18,18],[14,14,5,9,1,9,9],[14,14,5,9,1,9,0],[14,14,5,9,1,9,1],[14,14,5,9,1,9,2],[14,14,5,9,1,9,3],[14,14,5,9,1,9,4],[14,14,5,9,1,9,5],[14,14,5,9,1,9,6],[14,14,5,9,1,9,7],[14,14,5,9,1,9,8],[14,14,5,9,1,9,10],[14,14,5,9,1,9,11],[14,14,5,9,1,9,12],[14,14,5,9,1,9,13],[14,14,5,9,1,9,14],[14,14,5,9,1,9,15],[14,14,5,9,0,18,16],[14,14,5,9,0,18,17],[14,14,5,9,1,9,16],[14,14,5,9,1,9,17]]

private def states89 : List (List Nat) :=
  [[10,10,10,14,9,9,18],[10,10,10,14,10,10,18],[10,10,10,14,10,11,9],[10,10,10,14,10,10,9],[10,10,10,14,10,10,10],[10,10,10,14,10,10,11],[10,10,10,14,10,10,12],[10,10,10,14,10,10,13],[10,10,10,14,10,10,14],[10,10,10,14,10,10,15],[10,10,10,14,10,10,16],[10,10,10,14,10,10,17],[10,10,10,14,10,11,0],[10,10,10,14,10,11,1],[10,10,10,14,10,11,2],[10,10,10,14,10,11,3],[10,10,10,14,10,11,4],[10,10,10,14,10,11,5],[10,10,10,14,9,9,16],[10,10,10,14,9,9,17],[10,10,10,14,10,11,6],[10,10,10,14,10,11,7]]

private def states90 : List (List Nat) :=
  [[2,2,2,10,0,0,17],[2,2,2,10,0,0,18],[2,2,2,10,2,2,17],[2,2,2,10,2,2,18],[2,2,2,10,2,3,9],[2,2,2,10,2,4,0],[2,2,2,10,2,1,9],[2,2,2,10,2,2,0],[2,2,2,10,2,2,1],[2,2,2,10,2,2,2],[2,2,2,10,2,2,3],[2,2,2,10,2,2,4],[2,2,2,10,2,2,5],[2,2,2,10,2,2,6],[2,2,2,10,2,2,7],[2,2,2,10,2,2,8],[2,2,2,10,2,2,9],[2,2,2,10,2,2,10],[2,2,2,10,2,2,11],[2,2,2,10,2,2,12],[2,2,2,10,2,2,13],[2,2,2,10,2,2,14],[2,2,2,10,2,2,15],[2,2,2,10,2,2,16],[2,2,2,10,2,3,1],[2,2,2,10,2,3,2],[2,2,2,10,2,3,3],[2,2,2,10,2,3,4],[2,2,2,10,2,3,5],[2,2,2,10,2,3,6],[2,2,2,10,2,3,7],[2,2,2,10,2,3,8],[2,2,2,10,2,3,10],[2,2,2,10,2,3,11],[2,2,2,10,2,3,12],[2,2,2,10,0,0,13],[2,2,2,10,0,0,14],[2,2,2,10,0,0,15],[2,2,2,10,0,0,16],[2,2,2,10,2,3,13],[2,2,2,10,2,3,14],[2,2,2,10,2,3,15],[2,2,2,10,2,3,16]]

private def states91 : List (List Nat) :=
  [[4,4,4,3,1,0,8],[4,4,4,3,1,0,9],[4,4,4,3,3,4,10],[4,4,4,3,3,4,11],[4,4,4,3,3,5,12],[4,4,4,3,3,5,13],[4,4,4,3,3,6,4],[4,4,4,3,3,3,10],[4,4,4,3,3,3,11],[4,4,4,3,3,4,2],[4,4,4,3,3,4,3],[4,4,4,3,3,4,4],[4,4,4,3,3,4,5],[4,4,4,3,3,4,6],[4,4,4,3,3,4,7],[4,4,4,3,3,4,8],[4,4,4,3,3,4,9],[4,4,4,3,3,4,12],[4,4,4,3,3,5,4],[4,4,4,3,3,5,5],[4,4,4,3,3,5,6],[4,4,4,3,3,5,7],[4,4,4,3,3,5,8],[4,4,4,3,3,5,9],[4,4,4,3,3,5,10],[4,4,4,3,3,5,11],[4,4,4,3,1,0,4],[4,4,4,3,1,0,5],[4,4,4,3,1,0,6],[4,4,4,3,1,0,7]]

private def states92 : List (List Nat) :=
  [[8,8,6,2,0,16],[8,8,6,2,0,17],[8,8,6,2,0,18],[8,8,6,2,1,9],[8,8,6,6,9,0],[8,8,6,6,9,1],[8,8,6,6,9,2],[8,8,6,6,9,3],[8,8,6,6,11,4],[8,8,6,6,11,5],[8,8,6,6,11,6],[8,8,6,6,11,7],[8,8,6,6,12,8],[8,8,6,6,12,9],[8,8,6,6,7,0],[8,8,6,6,7,1],[8,8,6,6,7,2],[8,8,6,6,7,3],[8,8,6,6,8,4],[8,8,6,6,8,5],[8,8,6,6,8,6],[8,8,6,6,8,7],[8,8,6,6,8,8],[8,8,6,6,8,9],[8,8,6,6,8,10],[8,8,6,6,8,11],[8,8,6,6,8,12],[8,8,6,6,8,13],[8,8,6,6,8,14],[8,8,6,6,8,15],[8,8,6,6,8,16],[8,8,6,6,8,17],[8,8,6,6,8,18],[8,8,6,6,9,9],[8,8,6,6,9,4],[8,8,6,6,9,5],[8,8,6,6,10,8],[8,8,6,6,10,9],[8,8,6,6,10,10],[8,8,6,6,10,11],[8,8,6,6,10,12],[8,8,6,6,10,13],[8,8,6,6,10,14],[8,8,6,6,10,15],[8,8,6,6,10,16],[8,8,6,6,10,17],[8,8,6,6,10,18],[8,8,6,6,11,9],[8,8,6,6,11,0],[8,8,6,6,11,1],[8,8,6,6,11,2],[8,8,6,6,11,3],[8,8,6,2,0,8],[8,8,6,2,0,9],[8,8,6,2,0,10],[8,8,6,2,0,11],[8,8,6,2,0,12],[8,8,6,2,0,13],[8,8,6,2,0,14],[8,8,6,2,0,15]]

private def stepCover (H m : Bool) (u : Nat)
    (S T : List (List Nat)) : Bool :=
  S.all (fun A => ([0,1] : List Nat).all (fun beta =>
    let W := rawPrefix H false u A 0 beta
    let shift : Nat := (if m then 1 else 0)+2
    let B := W.drop shift
    decide (W.take shift =
        List.replicate shift ((u+u/10)%10+(u+u/10)%10) →
      B∈T)))

private theorem stepCover_mem (H m : Bool) (u : Nat)
    (S T : List (List Nat)) (A B : List Nat)
    (hc : stepCover H m u S T=true) (ha : A∈S)
    (he : ShortPrefixEdge H m u A B) :
    B∈T := by
  obtain ⟨beta,hbeta,hr⟩ := he
  have hbeta_mem : beta∈([0,1] : List Nat) := by
    simp only [List.mem_cons,List.mem_singleton]
    omega
  have hcA := List.all_eq_true.mp hc A ha
  have hcBeta := List.all_eq_true.mp hcA beta hbeta_mem
  have himp :
      (rawPrefix H false u A 0 beta).take ((if m then 1 else 0)+2) =
        List.replicate ((if m then 1 else 0)+2)
          ((u+u/10)%10+(u+u/10)%10) →
      (rawPrefix H false u A 0 beta).drop ((if m then 1 else 0)+2)∈T :=
    of_decide_eq_true hcBeta
  have ht :
      (rawPrefix H false u A 0 beta).take ((if m then 1 else 0)+2) =
        List.replicate ((if m then 1 else 0)+2)
          ((u+u/10)%10+(u+u/10)%10) := by
    rw [hr]
    cases m <;> rfl
  have hd :
      (rawPrefix H false u A 0 beta).drop ((if m then 1 else 0)+2)=B := by
    rw [hr]
    cases m <;> rfl
  rw [hd] at himp
  exact himp ht

private theorem start_mem (x : Nat) (hx : x≤18) :
    [8,8,13,9,9,18,x]∈states86 := by
  have hxCases : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 ∨ x=10 ∨ x=11 ∨ x=12 ∨ x=13 ∨ x=14 ∨ x=15 ∨ x=16 ∨ x=17 ∨ x=18 := by omega
  rcases hxCases with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 <;> subst x <;> decide

private theorem cover86 :
    stepCover true false 8 states86 states87=true := by
  decide +kernel

private theorem cover87 :
    stepCover false false 16 states87 states88=true := by
  decide +kernel

private theorem cover88 :
    stepCover true false 14 states88 states89=true := by
  decide +kernel

private theorem cover89 :
    stepCover false false 10 states89 states90=true := by
  decide +kernel

private theorem cover90 :
    stepCover true false 2 states90 states91=true := by
  decide +kernel

private theorem cover91 :
    stepCover false true 4 states91 states92=true := by
  decide +kernel

private theorem states92_prefix (A : List Nat) (ha : A∈states92) :
    A.take 3=[8,8,6] := by
  have allHeads : states92.all (fun B => decide (B.take 3=[8,8,6]))=true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp allHeads A ha)

theorem right228_phase86_prefix88139918_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw7 : ∀ t : Fin 228,7≤(R t).length)
    (a86 : coeff (R 86) 0=8) (b86 : coeff (R 86) 1=8)
    (c86 : coeff (R 86) 2=13) (d86 : coeff (R 86) 3=9)
    (f86 : coeff (R 86) 4=9) (s86 : coeff (R 86) 5=18) : False := by
  have hw6 (t : Fin 228) : 6≤(R t).length :=
    Nat.le_trans (by decide : 6≤7) (hw7 t)
  have bounded86 : bounded (R 86) := by
    intro x hx
    exact (h 86 (by decide)).1 x (by simp [hx])
  have x86b : coeff (R 86) 6≤18 := bounded_coeff (R 86) bounded86 6
  let P7 : Fin 228 → List Nat := fun t => (R t).take 7
  let P6 : Fin 228 → List Nat := fun t => (R t).take 6
  have row86 : P7 86=[8,8,13,9,9,18,coeff (R 86) 6] := by
    dsimp only [P7]
    change (R 86).take 7=[8,8,13,9,9,18,coeff (R 86) 6]
    rw [take_seven (R 86) (hw7 (86 : Fin 228)),a86,b86,c86,d86,f86,s86]
  have mem86 : P7 86∈states86 := by
    rw [row86]
    exact start_mem (coeff (R 86) 6) x86b

  have edge86 := right228_short_prefix_edge R 0 7 h hw7
    (by decide) (86 : Fin 228)
  change ShortPrefixEdge true false 8 (P7 86) (P7 87) at edge86
  have mem87 := stepCover_mem true false 8
    states86 states87 (P7 86) (P7 87)
    cover86 mem86 edge86

  have edge87 := right228_short_prefix_edge R 0 7 h hw7
    (by decide) (87 : Fin 228)
  change ShortPrefixEdge false false 16 (P7 87) (P7 88) at edge87
  have mem88 := stepCover_mem false false 16
    states87 states88 (P7 87) (P7 88)
    cover87 mem87 edge87

  have edge88 := right228_short_prefix_edge R 0 7 h hw7
    (by decide) (88 : Fin 228)
  change ShortPrefixEdge true false 14 (P7 88) (P7 89) at edge88
  have mem89 := stepCover_mem true false 14
    states88 states89 (P7 88) (P7 89)
    cover88 mem88 edge88

  have edge89 := right228_short_prefix_edge R 0 7 h hw7
    (by decide) (89 : Fin 228)
  change ShortPrefixEdge false false 10 (P7 89) (P7 90) at edge89
  have mem90 := stepCover_mem false false 10
    states89 states90 (P7 89) (P7 90)
    cover89 mem89 edge89

  have edge90 := right228_short_prefix_edge R 0 7 h hw7
    (by decide) (90 : Fin 228)
  change ShortPrefixEdge true false 2 (P7 90) (P7 91) at edge90
  have mem91 := stepCover_mem true false 2
    states90 states91 (P7 90) (P7 91)
    cover90 mem90 edge90

  have edge91 := right228_short_prefix_edge R 0 7 h hw7
    (by decide) (91 : Fin 228)
  change ShortPrefixEdge false true 4 (P7 91) (P6 92) at edge91
  have mem92 := stepCover_mem false true 4
    states91 states92 (P7 91) (P6 92)
    cover91 mem91 edge91

  have prefix92 := states92_prefix (P6 92) mem92
  dsimp only [P6] at prefix92
  change ((R 92).take 6).take 3=[8,8,6] at prefix92
  rw [take_six (R 92) (hw6 (92 : Fin 228))] at prefix92
  change [coeff (R 92) 0,coeff (R 92) 1,coeff (R 92) 2]=[8,8,6] at prefix92
  have a92 := congrArg (fun A : List Nat => A.headD 0) prefix92
  have b92 := congrArg (fun A : List Nat => A.tail.headD 0) prefix92
  have c92 := congrArg (fun A : List Nat => A.tail.tail.headD 0) prefix92
  change coeff (R 92) 0=8 at a92
  change coeff (R 92) 1=8 at b92
  change coeff (R 92) 2=6 at c92
  have c92lo : 6≤coeff (R 92) 2 := by rw [c92]; decide
  have c92hi : coeff (R 92) 2≤7 := by rw [c92]; decide
  exact N76RightPhaseNinetyThreePrefix1616Third1415Cut.right228_phase92_prefix88_third6to7_impossible
    R h a92 b92 c92lo c92hi

theorem right228_phase85_prefix44691418_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (a85 : coeff (R 85) 0=4) (b85 : coeff (R 85) 1=4)
    (c85 : coeff (R 85) 2=6) (d85 : coeff (R 85) 3=9)
    (f85 : coeff (R 85) 4=14) (s85 : coeff (R 85) 5=18) : False := by
  obtain ⟨hw7,_seventh⟩ :=
    N76RightPhaseEightyFivePrefix44691418SeventhLower.right228_phase85_prefix44691418_seventh_lower
      R h a85 b85 c85 d85 f85 s85
  have hw6 (t : Fin 228) : 6≤(R t).length :=
    Nat.le_trans (by decide : 6≤7) (hw7 t)
  obtain ⟨_width,_one85,a86,b86,c86,d86,f86⟩ :=
    N76RightPhaseEightySixPrefix88139FifthSmallCut.right228_phase85_prefix446914_necessary_shape
      R h a85 b85 c85 d85 f85
  have one85 :=
    (N76RightPhaseEightySixPrefix881399Sixth121617Cut.right228_phase85_prefix446914_sixth151718_carries
      R h a85 b85 c85 d85 f85).2.2 s85
  have row85six := split_six (R 85) (hw6 (85 : Fin 228))
  rw [a85,b85,c85,d85,f85] at row85six
  have edge85 := h 85 (by decide)
  change Accept (rightFrame (tableFrame 9) 0 4 8)
    ([4,4]++R 85) ([8,8]++R 86) at edge85
  rw [row85six] at edge85
  have out86 := actual_low_value (tableFrame 9) [4,4,4,4,6,9]
    ((R 85).drop 6) ([8,8]++R 86) 14 (coeff (R 85) 5) 0 4 8 6
    rfl rfl (padded_six_bound 8 (R 86) (hw6 (86 : Fin 228))) edge85
  change lowJointValue 14 (coeff (R 85) 5) 0
    (exitCarry ((R 85).drop 6).reverse (tableFrame 9).highIn)=
    (coeff (R 86) 4,coeff (R 86) 5) at out86
  have s86 : coeff (R 86) 5=18 := by
    simpa [lowJointValue,lowPairValue,s85,one85] using (congrArg Prod.snd out86).symm
  exact right228_phase86_prefix88139918_impossible
    R h hw7 a86 b86 c86 d86 f86 s86

#print axioms right228_phase86_prefix88139918_impossible
#print axioms right228_phase85_prefix44691418_impossible
end N76RightPhaseEightyFivePrefix44691418Cut
