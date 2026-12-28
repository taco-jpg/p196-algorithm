import P196.UniformCapGluing.RightVariablePrefixWindow
import P196.UniformCapPrefixGraph.ExistingRankCertificateApplied
import P196.UniformCapGluing.RightPhaseEightySixPrefix88139FifthSmallCut

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
Actual86[8,8,13,9,9] cannot have sixth12,16,17 with global width6.
The finite certificate retains six columns through91, five through98,
and four thereafter; moving91 and98 each shorten the known prefix.
Every literal cover uses rawPrefix and the existing complete pair rank.
No diagnostic producer, width7 premise, or newly classified rank is assumed.
The original frame highIn governs the actual omitted tail even when empty.
The original85 carry consequences derive width6 from the existing shape API.
All routine whole-support copies receive zero repeated mathematical credit.
-/
namespace N76RightPhaseEightySixPrefix881399Sixth121617Cut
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

private theorem take_pair (W : List Nat) (n : Nat) (hn : 2≤n) :
    (W.take n).headD 0=W.headD 0 ∧
    (W.take n).tail.headD 0=W.tail.headD 0 := by
  cases n with
  | zero => omega
  | succ n =>
      cases n with
      | zero => omega
      | succ n =>
          cases W with
          | nil => exact ⟨rfl,rfl⟩
          | cons a W =>
              cases W with
              | nil => exact ⟨rfl,rfl⟩
              | cons b T => exact ⟨rfl,rfl⟩

private theorem actual_take_rank_zero
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw3 : ∀ t : Fin 228,3≤(R t).length)
    (t : Fin 228) (n : Nat) (hn : 2≤n) :
    Six.rank (0 : Fin 2) t (((R t).take n).headD 0)
      (((R t).take n).tail.headD 0)=0 := by
  have zero := ExistingRankCertificate.right228_rank_zero
    (0 : Fin 2) R h hw3 t
  obtain ⟨first,second⟩ := take_pair (R t) n hn
  simpa only [first,second] using zero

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

private def states86 : List (List Nat) :=
  [[8,8,13,9,9,12],[8,8,13,9,9,16],[8,8,13,9,9,17]]

private def states87 : List (List Nat) :=
  [[16,16,12,4,0,3],[16,16,12,4,0,7],[16,16,12,4,0,8]]

private def states88 : List (List Nat) :=
  [[14,14,5,9,0,6],[14,14,5,9,0,7],[14,14,5,9,0,14],[14,14,5,9,0,15],[14,14,5,9,0,16],[14,14,5,9,0,17]]

private def states89 : List (List Nat) :=
  [[10,10,10,14,9,5],[10,10,10,14,9,6],[10,10,10,14,9,7],[10,10,10,14,9,8]]

private def states90 : List (List Nat) :=
  [[2,2,2,9,9,11],[2,2,2,9,9,12],[2,2,2,9,9,13],[2,2,2,9,9,14],[2,2,2,9,9,15],[2,2,2,9,9,16],[2,2,2,9,9,17],[2,2,2,9,9,18]]

private def states91 : List (List Nat) :=
  [[4,4,4,12,9,1],[4,4,4,12,9,2],[4,4,4,12,9,3],[4,4,4,12,9,4],[4,4,4,12,9,5],[4,4,4,12,9,6],[4,4,4,12,9,7],[4,4,4,12,9,8]]

private def states92 : List (List Nat) :=
  [[8,9,4,9,3],[8,9,4,9,4],[8,9,4,9,5],[8,9,4,9,6],[8,9,4,9,7],[8,9,4,9,8],[8,9,4,9,9],[8,9,4,9,10],[8,9,4,9,11],[8,9,4,9,12],[8,9,4,9,13],[8,9,4,9,14],[8,9,4,9,15],[8,9,4,9,16],[8,9,4,9,17],[8,9,4,9,18]]

private def states93 : List (List Nat) :=
  [[16,17,13,13,12],[16,17,13,13,13],[16,17,13,13,14],[16,17,13,13,15],[16,17,13,13,16],[16,17,13,13,17],[16,17,13,13,18],[16,17,13,14,0],[16,17,13,14,1],[16,17,13,14,2],[16,17,13,14,3],[16,17,13,14,4],[16,17,13,14,5],[16,17,13,14,6],[16,17,13,14,7],[16,17,13,14,8],[16,17,13,14,9]]

private def states94 : List (List Nat) :=
  [[14,16,8,8,5],[14,16,8,8,6],[14,16,8,8,7],[14,16,8,8,8],[14,16,8,8,9],[14,16,8,8,10],[14,16,8,8,11],[14,16,8,8,12],[14,16,8,8,13],[14,16,8,8,14],[14,16,8,8,15],[14,16,8,8,16],[14,16,8,8,17],[14,16,8,8,18],[14,16,8,9,1],[14,16,8,9,2],[14,16,8,9,3],[14,16,8,9,4],[14,16,8,9,5],[14,16,8,9,6],[14,16,8,9,7],[14,16,8,9,8],[14,16,8,9,9],[14,16,8,9,10],[14,16,8,9,11],[14,16,8,9,12],[14,16,8,9,13],[14,16,8,9,14],[14,16,8,9,15],[14,16,8,9,16],[14,16,8,9,17],[14,16,8,9,18],[14,16,8,10,0]]

private def states95 : List (List Nat) :=
  [[10,12,15,9,1],[10,12,15,16,9],[10,12,15,16,10],[10,12,15,16,11],[10,12,15,16,12],[10,12,15,16,13],[10,12,15,16,14],[10,12,15,16,15],[10,12,15,16,16],[10,12,15,16,17],[10,12,15,16,18],[10,12,15,17,10],[10,12,15,17,11],[10,12,15,17,12],[10,12,15,17,13],[10,12,15,17,14],[10,12,15,17,15],[10,12,15,17,16],[10,12,15,17,17],[10,12,15,17,18],[10,12,15,18,0],[10,12,15,18,1],[10,12,15,18,2],[10,12,15,18,3],[10,12,15,18,4],[10,12,15,18,5],[10,12,15,18,6],[10,12,15,18,7],[10,12,15,18,8],[10,12,15,18,9]]

private def states96 : List (List Nat) :=
  [[2,6,11,9,3],[2,6,11,9,4],[2,6,12,13,9],[2,6,12,14,0],[2,6,12,14,1],[2,6,12,14,2],[2,6,12,14,3],[2,6,12,14,4],[2,6,12,14,5],[2,6,12,14,6],[2,6,12,14,7],[2,6,12,14,8],[2,6,12,14,9],[2,6,12,14,10],[2,6,12,14,11],[2,6,12,14,12],[2,6,12,14,13],[2,6,12,14,14],[2,6,12,14,15],[2,6,12,14,16],[2,6,12,14,17],[2,6,12,14,18],[2,6,12,16,1],[2,6,12,16,2],[2,6,12,16,3],[2,6,12,16,4],[2,6,12,16,5],[2,6,12,16,6],[2,6,12,16,7],[2,6,12,16,8],[2,6,12,16,9],[2,6,12,16,10],[2,6,12,16,11],[2,6,12,16,12],[2,6,12,16,13],[2,6,12,16,14],[2,6,12,16,15],[2,6,12,16,16],[2,6,12,16,17],[2,6,12,16,18],[2,6,12,17,1],[2,6,12,17,2],[2,6,12,17,3],[2,6,12,17,4],[2,6,12,17,5],[2,6,12,17,6],[2,6,12,17,7],[2,6,12,17,8],[2,6,12,17,9],[2,6,12,17,10],[2,6,12,17,11],[2,6,12,17,12],[2,6,12,17,13],[2,6,12,17,14],[2,6,12,17,15],[2,6,12,17,16],[2,6,12,17,17],[2,6,12,17,18],[2,6,12,18,0]]

private def states97 : List (List Nat) :=
  [[4,8,8,1,13],[4,8,8,1,14],[4,8,9,7,3],[4,8,9,7,4],[4,8,9,8,4],[4,8,9,8,5],[4,8,9,8,6],[4,8,9,8,7],[4,8,9,8,8],[4,8,9,8,9],[4,8,9,8,10],[4,8,9,8,11],[4,8,9,8,12],[4,8,9,8,13],[4,8,9,8,14],[4,8,9,10,6],[4,8,9,10,7],[4,8,9,10,8],[4,8,9,10,9],[4,8,9,10,10],[4,8,9,10,11],[4,8,9,10,12],[4,8,9,10,13],[4,8,9,10,14],[4,8,9,10,15],[4,8,9,10,16],[4,8,9,11,7],[4,8,9,11,8],[4,8,9,11,9],[4,8,9,11,10],[4,8,9,11,11],[4,8,9,11,12],[4,8,9,11,13],[4,8,9,11,14],[4,8,9,11,15],[4,8,9,11,16],[4,8,9,11,17],[4,8,9,12,9]]

private def states98 : List (List Nat) :=
  [[8,17,9,0,9],[8,17,9,0,13],[8,17,9,0,14],[8,17,9,0,15],[8,17,9,0,16],[8,17,9,0,17],[8,17,9,0,18],[8,17,9,1,0],[8,17,9,1,1],[8,17,9,1,2],[8,17,9,1,3],[8,17,9,1,4],[8,17,9,1,5],[8,17,9,1,6],[8,17,9,1,7],[8,17,9,1,8],[8,17,9,1,9],[8,17,9,1,10],[8,17,9,1,11],[8,17,9,1,12],[8,17,9,1,13],[8,17,9,1,14],[8,17,9,2,9],[8,17,9,2,15],[8,17,9,2,16],[8,17,9,2,17],[8,17,9,2,18],[8,17,9,3,0],[8,17,9,3,1],[8,17,9,3,2],[8,17,9,3,3],[8,17,9,3,4],[8,17,9,3,5],[8,17,9,3,6],[8,17,9,3,7],[8,17,9,3,8],[8,17,9,3,9],[8,17,9,3,10],[8,17,9,3,11],[8,17,9,3,12],[8,17,9,3,13],[8,17,9,3,14],[8,17,9,3,15],[8,17,9,3,16],[8,17,9,4,9],[8,17,9,5,0]]

private def states99 : List (List Nat) :=
  [[16,7,10,4],[16,7,10,5],[16,7,10,6],[16,7,10,7],[16,7,10,8],[16,7,10,9],[16,7,10,10],[16,7,11,1],[16,7,11,2],[16,7,11,3],[16,7,11,4],[16,7,11,5],[16,7,11,6],[16,7,11,7],[16,7,11,8],[16,7,11,9],[16,7,11,10],[16,7,11,11],[16,7,12,8],[16,7,12,9],[16,7,12,10],[16,7,12,11],[16,7,12,12],[16,7,13,3],[16,7,13,4],[16,7,13,5],[16,7,13,6],[16,7,13,7],[16,7,13,8],[16,7,13,9],[16,7,13,10],[16,7,13,11],[16,7,13,12],[16,7,13,13],[16,7,14,13],[16,7,14,14],[16,7,15,5]]

private def states100 : List (List Nat) :=
  []

private def stepCover (t : Fin 228) (H m : Bool) (u : Nat)
    (S T : List (List Nat)) : Bool :=
  S.all (fun A => ([0,1] : List Nat).all (fun beta =>
    let W := rawPrefix H false u A 0 beta
    let shift : Nat := (if m then 1 else 0)+2
    let B := W.drop shift
    decide (W.take shift =
        List.replicate shift ((u+u/10)%10+(u+u/10)%10) →
      Six.rank (0 : Fin 2) (nextPhase t) (B.headD 0) (B.tail.headD 0)=0 →
      B∈T)))

private theorem stepCover_mem (t : Fin 228) (H m : Bool) (u : Nat)
    (S T : List (List Nat)) (A B : List Nat)
    (hc : stepCover t H m u S T=true) (ha : A∈S)
    (he : ShortPrefixEdge H m u A B)
    (hz : Six.rank (0 : Fin 2) (nextPhase t) (B.headD 0) (B.tail.headD 0)=0) :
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
      Six.rank (0 : Fin 2) (nextPhase t)
        (((rawPrefix H false u A 0 beta).drop ((if m then 1 else 0)+2)).headD 0)
        (((rawPrefix H false u A 0 beta).drop
          ((if m then 1 else 0)+2)).tail.headD 0)=0 →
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
  exact himp ht hz

private theorem start_mem (s : Nat) (hs : s=12 ∨ s=16 ∨ s=17) :
    [8,8,13,9,9,s]∈states86 := by
  rcases hs with hs | hs | hs <;> subst s <;> decide

private theorem cover86 :
    stepCover (86 : Fin 228) true false 8 states86 states87=true := by
  decide +kernel

private theorem cover87 :
    stepCover (87 : Fin 228) false false 16 states87 states88=true := by
  decide +kernel

private theorem cover88 :
    stepCover (88 : Fin 228) true false 14 states88 states89=true := by
  decide +kernel

private theorem cover89 :
    stepCover (89 : Fin 228) false false 10 states89 states90=true := by
  decide +kernel

private theorem cover90 :
    stepCover (90 : Fin 228) true false 2 states90 states91=true := by
  decide +kernel

private theorem cover91 :
    stepCover (91 : Fin 228) false true 4 states91 states92=true := by
  decide +kernel

private theorem cover92 :
    stepCover (92 : Fin 228) true false 8 states92 states93=true := by
  decide +kernel

private theorem cover93 :
    stepCover (93 : Fin 228) false false 16 states93 states94=true := by
  decide +kernel

private theorem cover94 :
    stepCover (94 : Fin 228) true false 14 states94 states95=true := by
  decide +kernel

private theorem cover95 :
    stepCover (95 : Fin 228) false false 10 states95 states96=true := by
  decide +kernel

private theorem cover96 :
    stepCover (96 : Fin 228) true false 2 states96 states97=true := by
  decide +kernel

private theorem cover97 :
    stepCover (97 : Fin 228) false false 4 states97 states98=true := by
  decide +kernel

private theorem cover98 :
    stepCover (98 : Fin 228) true true 8 states98 states99=true := by
  decide +kernel

private theorem cover99 :
    stepCover (99 : Fin 228) false false 16 states99 states100=true := by
  decide +kernel

theorem right228_phase86_prefix881399_sixth121617_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw6 : ∀ t : Fin 228,6≤(R t).length)
    (a86 : coeff (R 86) 0=8) (b86 : coeff (R 86) 1=8)
    (c86 : coeff (R 86) 2=13) (d86 : coeff (R 86) 3=9)
    (f86 : coeff (R 86) 4=9)
    (s86 : coeff (R 86) 5=12 ∨ coeff (R 86) 5=16 ∨
      coeff (R 86) 5=17) : False := by
  have hw5 (t : Fin 228) : 5≤(R t).length :=
    Nat.le_trans (by decide : 5≤6) (hw6 t)
  have hw4 (t : Fin 228) : 4≤(R t).length :=
    Nat.le_trans (by decide : 4≤6) (hw6 t)
  have hw3 (t : Fin 228) : 3≤(R t).length :=
    Nat.le_trans (by decide : 3≤6) (hw6 t)
  let P6 : Fin 228 → List Nat := fun t => (R t).take 6
  let P5 : Fin 228 → List Nat := fun t => (R t).take 5
  let P4 : Fin 228 → List Nat := fun t => (R t).take 4
  have row86 : P6 86=[8,8,13,9,9,coeff (R 86) 5] := by
    dsimp only [P6]
    change (R 86).take 6=[8,8,13,9,9,coeff (R 86) 5]
    rw [take_six (R 86) (hw6 (86 : Fin 228)),a86,b86,c86,d86,f86]
  have mem86 : P6 86∈states86 := by
    rw [row86]
    exact start_mem (coeff (R 86) 5) s86

  have edge86 := right228_short_prefix_edge R 0 6 h hw6
    (by decide) (86 : Fin 228)
  change ShortPrefixEdge true false 8 (P6 86) (P6 87) at edge86
  have zero87 := actual_take_rank_zero R h hw3 (87 : Fin 228)
    6 (by decide)
  have mem87 := stepCover_mem (86 : Fin 228) true false 8
    states86 states87 (P6 86) (P6 87)
    cover86 mem86 edge86 zero87

  have edge87 := right228_short_prefix_edge R 0 6 h hw6
    (by decide) (87 : Fin 228)
  change ShortPrefixEdge false false 16 (P6 87) (P6 88) at edge87
  have zero88 := actual_take_rank_zero R h hw3 (88 : Fin 228)
    6 (by decide)
  have mem88 := stepCover_mem (87 : Fin 228) false false 16
    states87 states88 (P6 87) (P6 88)
    cover87 mem87 edge87 zero88

  have edge88 := right228_short_prefix_edge R 0 6 h hw6
    (by decide) (88 : Fin 228)
  change ShortPrefixEdge true false 14 (P6 88) (P6 89) at edge88
  have zero89 := actual_take_rank_zero R h hw3 (89 : Fin 228)
    6 (by decide)
  have mem89 := stepCover_mem (88 : Fin 228) true false 14
    states88 states89 (P6 88) (P6 89)
    cover88 mem88 edge88 zero89

  have edge89 := right228_short_prefix_edge R 0 6 h hw6
    (by decide) (89 : Fin 228)
  change ShortPrefixEdge false false 10 (P6 89) (P6 90) at edge89
  have zero90 := actual_take_rank_zero R h hw3 (90 : Fin 228)
    6 (by decide)
  have mem90 := stepCover_mem (89 : Fin 228) false false 10
    states89 states90 (P6 89) (P6 90)
    cover89 mem89 edge89 zero90

  have edge90 := right228_short_prefix_edge R 0 6 h hw6
    (by decide) (90 : Fin 228)
  change ShortPrefixEdge true false 2 (P6 90) (P6 91) at edge90
  have zero91 := actual_take_rank_zero R h hw3 (91 : Fin 228)
    6 (by decide)
  have mem91 := stepCover_mem (90 : Fin 228) true false 2
    states90 states91 (P6 90) (P6 91)
    cover90 mem90 edge90 zero91

  have edge91 := right228_short_prefix_edge R 0 6 h hw6
    (by decide) (91 : Fin 228)
  change ShortPrefixEdge false true 4 (P6 91) (P5 92) at edge91
  have zero92 := actual_take_rank_zero R h hw3 (92 : Fin 228)
    5 (by decide)
  have mem92 := stepCover_mem (91 : Fin 228) false true 4
    states91 states92 (P6 91) (P5 92)
    cover91 mem91 edge91 zero92

  have edge92 := right228_short_prefix_edge R 0 5 h hw5
    (by decide) (92 : Fin 228)
  change ShortPrefixEdge true false 8 (P5 92) (P5 93) at edge92
  have zero93 := actual_take_rank_zero R h hw3 (93 : Fin 228)
    5 (by decide)
  have mem93 := stepCover_mem (92 : Fin 228) true false 8
    states92 states93 (P5 92) (P5 93)
    cover92 mem92 edge92 zero93

  have edge93 := right228_short_prefix_edge R 0 5 h hw5
    (by decide) (93 : Fin 228)
  change ShortPrefixEdge false false 16 (P5 93) (P5 94) at edge93
  have zero94 := actual_take_rank_zero R h hw3 (94 : Fin 228)
    5 (by decide)
  have mem94 := stepCover_mem (93 : Fin 228) false false 16
    states93 states94 (P5 93) (P5 94)
    cover93 mem93 edge93 zero94

  have edge94 := right228_short_prefix_edge R 0 5 h hw5
    (by decide) (94 : Fin 228)
  change ShortPrefixEdge true false 14 (P5 94) (P5 95) at edge94
  have zero95 := actual_take_rank_zero R h hw3 (95 : Fin 228)
    5 (by decide)
  have mem95 := stepCover_mem (94 : Fin 228) true false 14
    states94 states95 (P5 94) (P5 95)
    cover94 mem94 edge94 zero95

  have edge95 := right228_short_prefix_edge R 0 5 h hw5
    (by decide) (95 : Fin 228)
  change ShortPrefixEdge false false 10 (P5 95) (P5 96) at edge95
  have zero96 := actual_take_rank_zero R h hw3 (96 : Fin 228)
    5 (by decide)
  have mem96 := stepCover_mem (95 : Fin 228) false false 10
    states95 states96 (P5 95) (P5 96)
    cover95 mem95 edge95 zero96

  have edge96 := right228_short_prefix_edge R 0 5 h hw5
    (by decide) (96 : Fin 228)
  change ShortPrefixEdge true false 2 (P5 96) (P5 97) at edge96
  have zero97 := actual_take_rank_zero R h hw3 (97 : Fin 228)
    5 (by decide)
  have mem97 := stepCover_mem (96 : Fin 228) true false 2
    states96 states97 (P5 96) (P5 97)
    cover96 mem96 edge96 zero97

  have edge97 := right228_short_prefix_edge R 0 5 h hw5
    (by decide) (97 : Fin 228)
  change ShortPrefixEdge false false 4 (P5 97) (P5 98) at edge97
  have zero98 := actual_take_rank_zero R h hw3 (98 : Fin 228)
    5 (by decide)
  have mem98 := stepCover_mem (97 : Fin 228) false false 4
    states97 states98 (P5 97) (P5 98)
    cover97 mem97 edge97 zero98

  have edge98 := right228_short_prefix_edge R 0 5 h hw5
    (by decide) (98 : Fin 228)
  change ShortPrefixEdge true true 8 (P5 98) (P4 99) at edge98
  have zero99 := actual_take_rank_zero R h hw3 (99 : Fin 228)
    4 (by decide)
  have mem99 := stepCover_mem (98 : Fin 228) true true 8
    states98 states99 (P5 98) (P4 99)
    cover98 mem98 edge98 zero99

  have edge99 := right228_short_prefix_edge R 0 4 h hw4
    (by decide) (99 : Fin 228)
  change ShortPrefixEdge false false 16 (P4 99) (P4 100) at edge99
  have zero100 := actual_take_rank_zero R h hw3 (100 : Fin 228)
    4 (by decide)
  have mem100 := stepCover_mem (99 : Fin 228) false false 16
    states99 states100 (P4 99) (P4 100)
    cover99 mem99 edge99 zero100

  simp only [states100,List.not_mem_nil] at mem100

theorem right228_phase85_prefix446914_sixth151718_carries
    (R : Nat → List Nat) (h : Right228 R 0)
    (a85 : coeff (R 85) 0=4) (b85 : coeff (R 85) 1=4)
    (c85 : coeff (R 85) 2=6) (d85 : coeff (R 85) 3=9)
    (f85 : coeff (R 85) 4=14) :
    (coeff (R 85) 5=15 →
      exitCarry ((R 85).drop 6).reverse (tableFrame 9).highIn=0) ∧
    (coeff (R 85) 5=17 →
      exitCarry ((R 85).drop 6).reverse (tableFrame 9).highIn=0) ∧
    (coeff (R 85) 5=18 →
      exitCarry ((R 85).drop 6).reverse (tableFrame 9).highIn=1) := by
  obtain ⟨hw6,_one85,a86,b86,c86,d86,f86⟩ :=
    N76RightPhaseEightySixPrefix88139FifthSmallCut.right228_phase85_prefix446914_necessary_shape
      R h a85 b85 c85 d85 f85
  let G85 := exitCarry ((R 85).drop 6).reverse (tableFrame 9).highIn
  have gb85 : G85≤1 := actual_suffix_bound R h (85 : Fin 228) 6
  have gCases : G85=0 ∨ G85=1 := by omega
  have row85six := split_six (R 85) (hw6 (85 : Fin 228))
  rw [a85,b85,c85,d85,f85] at row85six
  have edge85 := h 85 (by decide)
  change Accept (rightFrame (tableFrame 9) 0 4 8)
    ([4,4]++R 85) ([8,8]++R 86) at edge85
  rw [row85six] at edge85
  have out86 := actual_low_value (tableFrame 9) [4,4,4,4,6,9]
    ((R 85).drop 6) ([8,8]++R 86) 14 (coeff (R 85) 5) 0 4 8 6
    rfl rfl (padded_six_bound 8 (R 86) (hw6 (86 : Fin 228))) edge85
  change lowJointValue 14 (coeff (R 85) 5) 0 G85=
    (coeff (R 86) 4,coeff (R 86) 5) at out86
  refine ⟨?_,?_,?_⟩
  · intro s85
    rcases gCases with hg | hg
    · exact hg
    · have s86 : coeff (R 86) 5=12 := by
        simpa [lowJointValue,lowPairValue,s85,hg] using (congrArg Prod.snd out86).symm
      exact (right228_phase86_prefix881399_sixth121617_impossible
        R h hw6 a86 b86 c86 d86 f86 (Or.inl s86)).elim
  · intro s85
    rcases gCases with hg | hg
    · exact hg
    · have s86 : coeff (R 86) 5=16 := by
        simpa [lowJointValue,lowPairValue,s85,hg] using (congrArg Prod.snd out86).symm
      exact (right228_phase86_prefix881399_sixth121617_impossible
        R h hw6 a86 b86 c86 d86 f86 (Or.inr (Or.inl s86))).elim
  · intro s85
    rcases gCases with hg | hg
    · have s86 : coeff (R 86) 5=17 := by
        simpa [lowJointValue,lowPairValue,s85,hg] using (congrArg Prod.snd out86).symm
      exact (right228_phase86_prefix881399_sixth121617_impossible
        R h hw6 a86 b86 c86 d86 f86 (Or.inr (Or.inr s86))).elim
    · exact hg

#print axioms right228_phase86_prefix881399_sixth121617_impossible
#print axioms right228_phase85_prefix446914_sixth151718_carries
end N76RightPhaseEightySixPrefix881399Sixth121617Cut
