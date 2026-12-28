import P196.UniformCapGluing.RightPhaseEightyFivePrefix446914WidthSeven
import P196.UniformCapGluing.RightPhaseEightyFivePrefix44691418Cut

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
Original86 prefix [8,8,13,9,9,11] is impossible with global width7.
The actual shortened-prefix API retains seven coefficients through91,
six through98, then five through100. Fourteen literal covers discharge
all1732 bounded suffix-carry transitions. The only positive-rank slices
are the already certified original98 pair[8,16] and100 pair[13,16];
the existing complete two-cell certificate is reused with no new
classification credit. No complete-word, uniform-width8 or new graph
assumption is made.
Actual85[4,4,6,9,14,15] supplies width7 and actual drop6 carry0.
Combining its exclusion with the separate reviewed sixth18 cut and the
existing lower bound gives sixth14/16/17, with carry0 when it is17.
All actual original-frame inlets are preserved by the projection API.
-/
namespace N76RightPhaseEightyFivePrefix446914SixthOptions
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
  [[8,8,13,9,9,11,0],[8,8,13,9,9,11,1],[8,8,13,9,9,11,2],[8,8,13,9,9,11,3],[8,8,13,9,9,11,4],[8,8,13,9,9,11,5],[8,8,13,9,9,11,6],[8,8,13,9,9,11,7],[8,8,13,9,9,11,8],[8,8,13,9,9,11,9],[8,8,13,9,9,11,10],[8,8,13,9,9,11,11],[8,8,13,9,9,11,12],[8,8,13,9,9,11,13],[8,8,13,9,9,11,14],[8,8,13,9,9,11,15],[8,8,13,9,9,11,16],[8,8,13,9,9,11,17],[8,8,13,9,9,11,18]]

private def states87 : List (List Nat) :=
  [[16,16,12,4,0,2,2],[16,16,12,4,0,2,3],[16,16,12,4,0,2,4],[16,16,12,4,0,2,5],[16,16,12,4,0,2,6],[16,16,12,4,0,2,7],[16,16,12,4,0,2,8],[16,16,12,4,0,2,9],[16,16,12,4,0,2,10],[16,16,12,4,0,2,1],[16,16,12,4,0,2,11]]

private def states88 : List (List Nat) :=
  [[14,14,5,9,0,4,4],[14,14,5,9,0,4,5],[14,14,5,9,0,4,6],[14,14,5,9,0,4,7],[14,14,5,9,0,4,8],[14,14,5,9,0,4,9],[14,14,5,9,0,4,10],[14,14,5,9,0,4,11],[14,14,5,9,0,4,12],[14,14,5,9,0,4,13],[14,14,5,9,0,4,14],[14,14,5,9,0,4,15],[14,14,5,9,0,4,16],[14,14,5,9,0,4,17],[14,14,5,9,0,4,18],[14,14,5,9,0,5,9],[14,14,5,9,0,5,0],[14,14,5,9,0,5,1],[14,14,5,9,0,4,2],[14,14,5,9,0,4,3],[14,14,5,9,0,5,2],[14,14,5,9,0,5,3]]

private def states89 : List (List Nat) :=
  [[10,10,10,14,9,4,8],[10,10,10,14,9,4,9],[10,10,10,14,9,4,10],[10,10,10,14,9,4,11],[10,10,10,14,9,4,12],[10,10,10,14,9,4,13],[10,10,10,14,9,4,14],[10,10,10,14,9,4,5],[10,10,10,14,9,4,6],[10,10,10,14,9,4,7],[10,10,10,14,9,5,14],[10,10,10,14,9,5,15],[10,10,10,14,9,5,5],[10,10,10,14,9,5,6],[10,10,10,14,9,5,7],[10,10,10,14,9,5,8]]

private def states90 : List (List Nat) :=
  [[2,2,2,9,9,9,16],[2,2,2,9,9,9,17],[2,2,2,9,9,9,18],[2,2,2,9,9,10,9],[2,2,2,9,9,10,0],[2,2,2,9,9,10,1],[2,2,2,9,9,10,2],[2,2,2,9,9,10,3],[2,2,2,9,9,10,4],[2,2,2,9,9,10,5],[2,2,2,9,9,10,6],[2,2,2,9,9,10,7],[2,2,2,9,9,10,8],[2,2,2,9,9,9,10],[2,2,2,9,9,9,11],[2,2,2,9,9,9,12],[2,2,2,9,9,9,13],[2,2,2,9,9,9,14],[2,2,2,9,9,9,15],[2,2,2,9,9,12,8],[2,2,2,9,9,12,9],[2,2,2,9,9,12,10],[2,2,2,9,9,12,11],[2,2,2,9,9,11,10],[2,2,2,9,9,11,11],[2,2,2,9,9,11,12],[2,2,2,9,9,11,13],[2,2,2,9,9,11,14],[2,2,2,9,9,11,15],[2,2,2,9,9,11,16],[2,2,2,9,9,11,17]]

private def states91 : List (List Nat) :=
  [[4,4,4,12,9,9,6],[4,4,4,12,9,9,7],[4,4,4,12,9,9,8],[4,4,4,12,9,0,0],[4,4,4,12,9,0,1],[4,4,4,12,9,0,2],[4,4,4,12,9,0,3],[4,4,4,12,9,0,4],[4,4,4,12,9,0,5],[4,4,4,12,9,0,6],[4,4,4,12,9,0,7],[4,4,4,12,9,0,8],[4,4,4,12,9,0,9],[4,4,4,12,9,9,0],[4,4,4,12,9,9,1],[4,4,4,12,9,9,2],[4,4,4,12,9,9,3],[4,4,4,12,9,9,4],[4,4,4,12,9,9,5],[4,4,4,12,9,2,11],[4,4,4,12,9,2,2],[4,4,4,12,9,2,3],[4,4,4,12,9,2,4],[4,4,4,12,9,2,5],[4,4,4,12,9,1,3],[4,4,4,12,9,1,4],[4,4,4,12,9,1,5],[4,4,4,12,9,1,6],[4,4,4,12,9,1,7],[4,4,4,12,9,1,8],[4,4,4,12,9,1,9],[4,4,4,12,9,1,10]]

private def states92 : List (List Nat) :=
  [[8,9,4,9,9,13],[8,9,4,9,9,14],[8,9,4,9,9,15],[8,9,4,9,9,16],[8,9,4,9,9,17],[8,9,4,9,9,18],[8,9,4,9,1,0],[8,9,4,9,1,1],[8,9,4,9,1,2],[8,9,4,9,1,3],[8,9,4,9,1,4],[8,9,4,9,1,5],[8,9,4,9,1,6],[8,9,4,9,1,7],[8,9,4,9,1,8],[8,9,4,9,1,9],[8,9,4,9,1,10],[8,9,4,9,1,11],[8,9,4,9,1,12],[8,9,4,9,1,13],[8,9,4,9,1,14],[8,9,4,9,1,15],[8,9,4,9,1,16],[8,9,4,9,1,17],[8,9,4,9,1,18],[8,9,4,9,2,9],[8,9,4,9,9,1],[8,9,4,9,9,2],[8,9,4,9,9,3],[8,9,4,9,9,4],[8,9,4,9,9,5],[8,9,4,9,9,6],[8,9,4,9,9,7],[8,9,4,9,9,8],[8,9,4,9,9,9],[8,9,4,9,9,10],[8,9,4,9,9,11],[8,9,4,9,9,12],[8,9,4,9,6,2],[8,9,4,9,6,3],[8,9,4,9,5,4],[8,9,4,9,5,5],[8,9,4,9,5,6],[8,9,4,9,5,7],[8,9,4,9,5,8],[8,9,4,9,5,9],[8,9,4,9,5,10],[8,9,4,9,5,11],[8,9,4,9,3,6],[8,9,4,9,3,7],[8,9,4,9,3,8],[8,9,4,9,3,9],[8,9,4,9,3,10],[8,9,4,9,3,11],[8,9,4,9,3,12],[8,9,4,9,3,13],[8,9,4,9,3,14],[8,9,4,9,3,15],[8,9,4,9,3,16],[8,9,4,9,3,17],[8,9,4,9,3,18],[8,9,4,9,4,9],[8,9,4,9,4,0],[8,9,4,9,4,1]]

private def states93 : List (List Nat) :=
  [[16,17,13,14,9,3],[16,17,13,14,9,4],[16,17,13,14,9,5],[16,17,13,14,9,6],[16,17,13,14,9,7],[16,17,13,14,9,8],[16,17,13,13,10,1],[16,17,13,13,10,2],[16,17,13,13,10,3],[16,17,13,13,10,4],[16,17,13,13,10,5],[16,17,13,13,10,6],[16,17,13,13,10,7],[16,17,13,13,10,8],[16,17,13,13,10,9],[16,17,13,13,10,10],[16,17,13,13,10,11],[16,17,13,13,11,11],[16,17,13,13,11,12],[16,17,13,13,18,10],[16,17,13,13,18,11],[16,17,13,13,18,12],[16,17,13,13,18,13],[16,17,13,13,18,14],[16,17,13,13,18,15],[16,17,13,13,18,16],[16,17,13,13,18,17],[16,17,13,13,18,18],[16,17,13,14,9,9],[16,17,13,14,9,0],[16,17,13,14,9,1],[16,17,13,14,9,2],[16,17,13,13,15,8],[16,17,13,13,15,9],[16,17,13,13,14,9],[16,17,13,13,14,10],[16,17,13,13,14,11],[16,17,13,13,14,12],[16,17,13,13,14,13],[16,17,13,13,14,14],[16,17,13,13,14,15],[16,17,13,13,14,6],[16,17,13,13,14,7],[16,17,13,13,12,9],[16,17,13,13,12,10],[16,17,13,13,12,11],[16,17,13,13,12,12],[16,17,13,13,12,13],[16,17,13,13,12,4],[16,17,13,13,12,5],[16,17,13,13,12,6],[16,17,13,13,12,7],[16,17,13,13,12,8],[16,17,13,13,13,13],[16,17,13,13,13,14],[16,17,13,13,13,4],[16,17,13,13,13,5]]

private def states94 : List (List Nat) :=
  [[14,16,8,9,9,7],[14,16,8,9,9,8],[14,16,8,9,9,9],[14,16,8,9,9,10],[14,16,8,9,9,11],[14,16,8,9,9,12],[14,16,8,9,9,13],[14,16,8,9,9,14],[14,16,8,9,9,15],[14,16,8,9,9,16],[14,16,8,9,9,17],[14,16,8,9,9,18],[14,16,8,8,1,3],[14,16,8,8,1,4],[14,16,8,8,1,5],[14,16,8,8,1,6],[14,16,8,8,1,7],[14,16,8,8,1,8],[14,16,8,8,1,9],[14,16,8,8,1,10],[14,16,8,8,1,11],[14,16,8,8,1,12],[14,16,8,8,1,13],[14,16,8,8,1,14],[14,16,8,8,1,15],[14,16,8,8,1,16],[14,16,8,8,1,17],[14,16,8,8,1,18],[14,16,8,8,2,0],[14,16,8,8,2,1],[14,16,8,8,2,2],[14,16,8,8,2,3],[14,16,8,8,2,4],[14,16,8,8,4,3],[14,16,8,8,4,4],[14,16,8,8,4,5],[14,16,8,8,4,6],[14,16,8,8,18,1],[14,16,8,8,18,2],[14,16,8,8,18,3],[14,16,8,8,18,4],[14,16,8,8,18,5],[14,16,8,8,18,6],[14,16,8,8,18,7],[14,16,8,8,18,8],[14,16,8,8,18,9],[14,16,8,8,18,10],[14,16,8,8,18,11],[14,16,8,8,18,12],[14,16,8,8,18,13],[14,16,8,8,18,14],[14,16,8,8,18,15],[14,16,8,8,18,16],[14,16,8,8,18,17],[14,16,8,8,18,18],[14,16,8,10,0,0],[14,16,8,9,9,1],[14,16,8,9,9,2],[14,16,8,9,9,3],[14,16,8,9,9,4],[14,16,8,9,9,5],[14,16,8,9,9,6],[14,16,8,8,11,17],[14,16,8,8,11,18],[14,16,8,8,11,9],[14,16,8,8,12,0],[14,16,8,8,9,9],[14,16,8,8,10,0],[14,16,8,8,10,1],[14,16,8,8,10,2],[14,16,8,8,10,3],[14,16,8,8,10,4],[14,16,8,8,10,5],[14,16,8,8,10,6],[14,16,8,8,10,7],[14,16,8,8,10,8],[14,16,8,8,10,9],[14,16,8,8,10,10],[14,16,8,8,10,11],[14,16,8,8,10,12],[14,16,8,8,9,13],[14,16,8,8,9,14],[14,16,8,8,9,15],[14,16,8,8,9,16],[14,16,8,8,5,9],[14,16,8,8,6,0],[14,16,8,8,6,1],[14,16,8,8,6,2],[14,16,8,8,6,3],[14,16,8,8,6,4],[14,16,8,8,6,5],[14,16,8,8,6,6],[14,16,8,8,6,7],[14,16,8,8,6,8],[14,16,8,8,5,10],[14,16,8,8,5,11],[14,16,8,8,5,12],[14,16,8,8,5,13],[14,16,8,8,5,14],[14,16,8,8,5,15],[14,16,8,8,5,16],[14,16,8,8,5,17],[14,16,8,8,5,18],[14,16,8,8,8,7],[14,16,8,8,8,8],[14,16,8,8,8,9],[14,16,8,8,8,10],[14,16,8,8,7,9],[14,16,8,8,7,10],[14,16,8,8,7,11],[14,16,8,8,7,12]]

private def states95 : List (List Nat) :=
  [[10,12,15,17,18,16],[10,12,15,17,18,17],[10,12,15,17,18,18],[10,12,15,18,9,9],[10,12,15,18,9,0],[10,12,15,18,9,1],[10,12,15,18,9,2],[10,12,15,18,9,3],[10,12,15,18,9,4],[10,12,15,18,9,5],[10,12,15,18,9,6],[10,12,15,18,9,7],[10,12,15,18,9,8],[10,12,15,16,9,4],[10,12,15,16,9,5],[10,12,15,16,9,6],[10,12,15,16,9,7],[10,12,15,16,9,8],[10,12,15,16,9,9],[10,12,15,16,9,10],[10,12,15,16,9,11],[10,12,15,16,9,2],[10,12,15,16,9,3],[10,12,15,16,10,2],[10,12,15,16,10,3],[10,12,15,16,10,4],[10,12,15,16,10,5],[10,12,15,16,10,6],[10,12,15,16,12,7],[10,12,15,16,12,8],[10,12,15,16,12,9],[10,12,15,16,12,10],[10,12,15,16,17,10],[10,12,15,16,17,11],[10,12,15,16,17,12],[10,12,15,16,17,13],[10,12,15,16,17,14],[10,12,15,16,17,15],[10,12,15,16,17,16],[10,12,15,16,17,17],[10,12,15,16,17,8],[10,12,15,16,17,9],[10,12,15,16,17,18],[10,12,15,9,1,0],[10,12,15,17,18,10],[10,12,15,17,18,11],[10,12,15,17,18,12],[10,12,15,17,18,13],[10,12,15,17,18,14],[10,12,15,17,18,15],[10,12,15,16,10,10],[10,12,15,16,10,11],[10,12,15,16,10,1],[10,12,15,16,11,3],[10,12,15,16,18,9],[10,12,15,16,9,1],[10,12,15,16,9,0],[10,12,15,16,18,3],[10,12,15,16,18,4],[10,12,15,16,18,5],[10,12,15,16,18,6],[10,12,15,16,13,14],[10,12,15,16,13,15],[10,12,15,16,14,6],[10,12,15,16,14,7],[10,12,15,16,14,8],[10,12,15,16,14,9],[10,12,15,16,14,10],[10,12,15,16,14,11],[10,12,15,16,14,12],[10,12,15,16,14,13],[10,12,15,16,14,14],[10,12,15,16,13,6],[10,12,15,16,13,7],[10,12,15,16,13,8],[10,12,15,16,13,9],[10,12,15,16,13,10],[10,12,15,16,13,11],[10,12,15,16,13,12],[10,12,15,16,13,13],[10,12,15,16,16,15],[10,12,15,16,16,16],[10,12,15,16,16,17],[10,12,15,16,16,18],[10,12,15,16,16,9],[10,12,15,16,15,16],[10,12,15,16,15,17],[10,12,15,16,15,8],[10,12,15,16,15,9],[10,12,15,16,15,10]]

private def states96 : List (List Nat) :=
  [[2,6,12,16,18,13],[2,6,12,16,18,14],[2,6,12,16,18,15],[2,6,12,16,18,16],[2,6,12,16,18,17],[2,6,12,16,18,18],[2,6,12,17,9,9],[2,6,12,18,0,0],[2,6,12,17,9,1],[2,6,12,17,9,2],[2,6,12,17,9,3],[2,6,12,17,9,4],[2,6,12,17,9,5],[2,6,12,17,9,6],[2,6,12,17,9,7],[2,6,12,17,9,8],[2,6,12,17,9,10],[2,6,12,17,9,11],[2,6,12,17,9,12],[2,6,12,17,9,13],[2,6,12,17,9,14],[2,6,12,17,9,15],[2,6,12,17,9,16],[2,6,12,17,9,17],[2,6,12,17,9,18],[2,6,12,13,9,9],[2,6,12,13,9,10],[2,6,12,13,9,11],[2,6,12,13,9,12],[2,6,12,13,9,13],[2,6,12,13,9,14],[2,6,12,13,9,15],[2,6,12,13,9,16],[2,6,12,13,9,17],[2,6,12,13,9,18],[2,6,12,14,0,0],[2,6,12,14,0,1],[2,6,12,14,0,2],[2,6,12,14,0,3],[2,6,12,14,0,4],[2,6,12,13,9,5],[2,6,12,13,9,6],[2,6,12,13,9,7],[2,6,12,13,9,8],[2,6,12,14,1,5],[2,6,12,14,1,6],[2,6,12,14,1,7],[2,6,12,14,1,8],[2,6,12,14,1,9],[2,6,12,14,1,10],[2,6,12,14,1,11],[2,6,12,14,1,12],[2,6,12,14,1,13],[2,6,12,14,1,14],[2,6,12,14,5,15],[2,6,12,14,5,16],[2,6,12,14,5,17],[2,6,12,14,5,18],[2,6,12,14,5,9],[2,6,12,14,6,0],[2,6,12,14,6,1],[2,6,12,14,6,2],[2,6,12,14,16,1],[2,6,12,14,16,2],[2,6,12,14,16,3],[2,6,12,14,16,4],[2,6,12,14,16,5],[2,6,12,14,16,6],[2,6,12,14,16,7],[2,6,12,14,16,8],[2,6,12,14,16,9],[2,6,12,14,16,10],[2,6,12,14,16,11],[2,6,12,14,16,12],[2,6,12,14,16,13],[2,6,12,14,16,14],[2,6,12,14,16,15],[2,6,12,14,16,16],[2,6,12,14,15,17],[2,6,12,14,15,18],[2,6,12,14,15,9],[2,6,12,14,16,0],[2,6,12,14,16,17],[2,6,12,14,16,18],[2,6,11,9,3,0],[2,6,11,9,3,1],[2,6,12,16,18,1],[2,6,12,16,18,2],[2,6,12,16,18,3],[2,6,12,16,18,4],[2,6,12,16,18,5],[2,6,12,16,18,6],[2,6,12,16,18,7],[2,6,12,16,18,8],[2,6,12,16,18,9],[2,6,12,16,18,10],[2,6,12,16,18,11],[2,6,12,16,18,12],[2,6,12,14,2,1],[2,6,12,14,2,2],[2,6,12,14,2,3],[2,6,12,14,2,4],[2,6,12,14,1,3],[2,6,12,14,1,4],[2,6,12,14,3,7],[2,6,12,14,3,8],[2,6,12,14,17,9],[2,6,12,14,18,0],[2,6,12,13,9,3],[2,6,12,13,9,4],[2,6,12,13,9,1],[2,6,12,13,9,2],[2,6,12,14,17,7],[2,6,12,14,17,8],[2,6,12,14,17,10],[2,6,12,14,17,11],[2,6,12,14,17,12],[2,6,12,14,17,13],[2,6,12,14,17,14],[2,6,12,14,8,9],[2,6,12,14,8,10],[2,6,12,14,8,11],[2,6,12,14,8,12],[2,6,12,14,9,13],[2,6,12,14,9,14],[2,6,12,14,9,15],[2,6,12,14,9,16],[2,6,12,14,9,17],[2,6,12,14,9,18],[2,6,12,14,9,9],[2,6,12,14,10,0],[2,6,12,14,10,1],[2,6,12,14,10,2],[2,6,12,14,10,3],[2,6,12,14,10,4],[2,6,12,14,10,5],[2,6,12,14,10,6],[2,6,12,14,10,7],[2,6,12,14,10,8],[2,6,12,14,10,9],[2,6,12,14,10,10],[2,6,12,14,7,13],[2,6,12,14,7,14],[2,6,12,14,7,15],[2,6,12,14,7,16],[2,6,12,14,7,17],[2,6,12,14,7,18],[2,6,12,14,7,9],[2,6,12,14,8,0],[2,6,12,14,8,1],[2,6,12,14,8,2],[2,6,12,14,8,3],[2,6,12,14,8,4],[2,6,12,14,8,5],[2,6,12,14,8,6],[2,6,12,14,8,7],[2,6,12,14,8,8],[2,6,12,14,14,11],[2,6,12,14,14,12],[2,6,12,14,14,13],[2,6,12,14,14,14],[2,6,12,14,14,15],[2,6,12,14,14,16],[2,6,12,14,14,17],[2,6,12,14,14,18],[2,6,12,14,13,9],[2,6,12,14,14,0],[2,6,12,14,12,13],[2,6,12,14,12,14],[2,6,12,14,12,15],[2,6,12,14,12,16],[2,6,12,14,11,17],[2,6,12,14,11,18],[2,6,12,14,11,9],[2,6,12,14,12,0],[2,6,12,14,12,1],[2,6,12,14,12,2]]

private def states97 : List (List Nat) :=
  [[4,8,9,10,16,13],[4,8,9,10,16,14],[4,8,9,10,16,15],[4,8,9,10,16,16],[4,8,9,10,16,17],[4,8,9,10,16,18],[4,8,9,11,7,9],[4,8,9,11,8,0],[4,8,9,12,9,0],[4,8,9,11,7,11],[4,8,9,11,7,12],[4,8,9,11,7,13],[4,8,9,11,7,14],[4,8,9,11,7,15],[4,8,9,11,7,16],[4,8,9,11,7,17],[4,8,9,11,7,18],[4,8,9,11,8,1],[4,8,9,11,8,2],[4,8,9,11,8,3],[4,8,9,11,8,4],[4,8,9,11,8,5],[4,8,9,11,8,6],[4,8,9,11,8,7],[4,8,9,11,8,8],[4,8,9,11,8,9],[4,8,9,7,3,9],[4,8,9,7,4,0],[4,8,9,7,4,1],[4,8,9,7,4,2],[4,8,9,7,4,3],[4,8,9,7,4,4],[4,8,9,7,4,5],[4,8,9,7,4,6],[4,8,9,7,4,7],[4,8,9,7,4,8],[4,8,9,7,4,9],[4,8,9,8,5,0],[4,8,9,8,5,1],[4,8,9,8,5,2],[4,8,9,8,5,3],[4,8,9,8,5,4],[4,8,9,7,3,15],[4,8,9,7,3,16],[4,8,9,7,3,17],[4,8,9,7,3,18],[4,8,9,8,6,6],[4,8,9,8,6,7],[4,8,9,8,6,8],[4,8,9,8,6,9],[4,8,9,8,6,10],[4,8,9,8,6,11],[4,8,9,8,6,2],[4,8,9,8,6,3],[4,8,9,8,6,4],[4,8,9,8,6,5],[4,8,9,8,10,11],[4,8,9,8,10,12],[4,8,9,8,10,13],[4,8,9,8,10,14],[4,8,9,8,10,15],[4,8,9,8,11,6],[4,8,9,8,11,7],[4,8,9,8,11,8],[4,8,9,8,12,8],[4,8,9,8,12,9],[4,8,9,8,12,10],[4,8,9,8,12,11],[4,8,9,8,12,12],[4,8,9,8,12,13],[4,8,9,8,12,14],[4,8,9,8,12,15],[4,8,9,8,12,6],[4,8,9,8,12,7],[4,8,9,8,11,14],[4,8,9,8,11,15],[4,8,9,8,11,5],[4,8,9,8,12,16],[4,8,8,1,13,3],[4,8,8,1,13,4],[4,8,9,10,16,10],[4,8,9,10,16,11],[4,8,9,10,16,12],[4,8,9,10,16,8],[4,8,9,10,16,9],[4,8,9,8,7,3],[4,8,9,8,7,4],[4,8,9,8,7,5],[4,8,9,8,7,6],[4,8,9,8,8,10],[4,8,9,8,8,11],[4,8,9,8,13,7],[4,8,9,8,13,8],[4,8,9,8,14,9],[4,8,9,7,3,13],[4,8,9,7,3,14],[4,8,9,7,3,11],[4,8,9,7,3,12],[4,8,9,8,13,15],[4,8,9,8,13,16],[4,8,9,8,13,9],[4,8,9,8,13,10],[4,8,9,8,13,11],[4,8,9,8,13,12],[4,8,9,8,13,13],[4,8,9,8,13,17],[4,8,9,8,13,18],[4,8,9,8,5,5],[4,8,9,8,5,6],[4,8,9,8,5,7],[4,8,9,8,5,8],[4,8,9,8,5,9],[4,8,9,8,4,9],[4,8,9,8,6,1],[4,8,9,8,6,0],[4,8,9,8,12,17],[4,8,9,8,13,14],[4,8,9,8,10,7],[4,8,9,8,10,8],[4,8,9,8,10,9],[4,8,9,8,10,10],[4,8,9,8,9,3],[4,8,9,8,9,4],[4,8,9,8,10,5],[4,8,9,8,8,7],[4,8,9,8,8,8],[4,8,9,8,8,9],[4,8,9,8,7,10],[4,8,9,8,7,11],[4,8,9,8,7,1],[4,8,9,8,7,2],[4,8,9,8,8,3],[4,8,9,8,8,4],[4,8,9,8,8,5]]

private def states98 : List (List Nat) :=
  [[8,17,9,1,14,7],[8,17,9,1,14,8],[8,17,9,1,14,9],[8,17,9,1,14,10],[8,17,9,1,14,11],[8,17,9,1,14,12],[8,17,9,1,14,13],[8,17,9,1,14,14],[8,17,9,1,14,15],[8,17,9,1,14,16],[8,17,9,1,14,17],[8,17,9,1,14,18],[8,17,9,2,15,18],[8,17,9,2,16,9],[8,17,9,2,17,0],[8,17,9,2,17,1],[8,17,9,4,9,1],[8,17,9,4,9,2],[8,17,9,2,16,2],[8,17,9,2,16,3],[8,17,9,2,16,4],[8,17,9,2,16,5],[8,17,9,2,16,6],[8,17,9,2,16,7],[8,17,9,2,16,8],[8,17,9,2,16,10],[8,17,9,2,16,11],[8,17,9,2,16,12],[8,17,9,2,16,13],[8,17,9,2,16,14],[8,17,9,2,16,15],[8,17,9,2,16,16],[8,17,9,2,16,17],[8,17,9,2,17,2],[8,17,9,2,17,3],[8,17,9,2,17,4],[8,17,9,2,17,5],[8,17,9,2,17,6],[8,17,9,2,17,7],[8,17,9,2,17,8],[8,17,9,2,17,9],[8,17,9,2,17,10],[8,17,9,2,17,11],[8,17,9,2,17,12],[8,17,9,2,17,13],[8,17,9,2,17,14],[8,17,9,2,17,15],[8,17,9,2,17,16],[8,17,9,2,17,17],[8,17,9,2,17,18],[8,17,9,2,18,9],[8,17,9,1,14,1],[8,17,9,1,14,2],[8,17,9,1,14,3],[8,17,9,1,14,4],[8,17,9,1,14,5],[8,17,9,1,14,6],[8,17,9,1,13,17],[8,17,9,1,13,18],[8,17,9,1,13,9],[8,17,9,1,14,0]]

private def states99 : List (List Nat) :=
  [[16,7,11,6,12],[16,7,11,6,13],[16,7,11,6,4],[16,7,11,6,5],[16,7,11,6,6],[16,7,11,6,7],[16,7,11,6,8],[16,7,11,6,9],[16,7,11,6,10],[16,7,11,6,11],[16,7,11,6,14],[16,7,12,8,15],[16,7,12,9,6],[16,7,12,9,7],[16,7,12,10,8],[16,7,12,10,9],[16,7,14,13,10],[16,7,14,13,11],[16,7,12,9,9],[16,7,12,9,10],[16,7,12,9,11],[16,7,12,9,12],[16,7,12,9,13],[16,7,12,9,14],[16,7,12,9,15],[16,7,12,9,8],[16,7,12,10,10],[16,7,12,10,11],[16,7,12,10,12],[16,7,12,10,13],[16,7,12,10,14],[16,7,12,10,15],[16,7,12,10,16],[16,7,12,10,7],[16,7,12,10,17],[16,7,12,11,8],[16,7,12,11,9],[16,7,11,5,12],[16,7,11,5,13],[16,7,11,5,3],[16,7,11,5,4]]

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

private theorem start_mem (x : Nat) (hx : x≤18) :
    [8,8,13,9,9,11,x]∈states86 := by
  have hxCases : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 ∨ x=10 ∨ x=11 ∨ x=12 ∨ x=13 ∨ x=14 ∨ x=15 ∨ x=16 ∨ x=17 ∨ x=18 := by omega
  rcases hxCases with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 <;> subst x <;> decide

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

private theorem sixth_survivors
    (s : Nat) (hlo : 14≤s) (hhi : s≤18)
    (h15 : s≠15) (h18 : s≠18) : s=14 ∨ s=16 ∨ s=17 := by
  omega

theorem right228_phase86_prefix88139911_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw7 : ∀ t : Fin 228,7≤(R t).length)
    (a86 : coeff (R 86) 0=8) (b86 : coeff (R 86) 1=8)
    (c86 : coeff (R 86) 2=13) (d86 : coeff (R 86) 3=9)
    (f86 : coeff (R 86) 4=9) (s86 : coeff (R 86) 5=11) : False := by
  have hw6 (t : Fin 228) : 6≤(R t).length :=
    Nat.le_trans (by decide : 6≤7) (hw7 t)
  have hw5 (t : Fin 228) : 5≤(R t).length :=
    Nat.le_trans (by decide : 5≤7) (hw7 t)
  have hw3 (t : Fin 228) : 3≤(R t).length :=
    Nat.le_trans (by decide : 3≤7) (hw7 t)
  have bounded86 : bounded (R 86) := by
    intro x hx
    exact (h 86 (by decide)).1 x (by simp [hx])
  have x86b : coeff (R 86) 6≤18 := bounded_coeff (R 86) bounded86 6
  let P7 : Fin 228 → List Nat := fun t => (R t).take 7
  let P6 : Fin 228 → List Nat := fun t => (R t).take 6
  let P5 : Fin 228 → List Nat := fun t => (R t).take 5
  have row86 : P7 86=[8,8,13,9,9,11,coeff (R 86) 6] := by
    change (R 86).take 7=[8,8,13,9,9,11,coeff (R 86) 6]
    rw [take_seven (R 86) (hw7 (86 : Fin 228)),a86,b86,c86,d86,f86,s86]
  have mem86 : P7 86∈states86 := by
    rw [row86]
    exact start_mem (coeff (R 86) 6) x86b

  have edge86 := right228_short_prefix_edge R 0 7 h hw7
    (by decide) (86 : Fin 228)
  change ShortPrefixEdge true false 8 (P7 86) (P7 87) at edge86
  have zero87 := actual_take_rank_zero R h hw3 (87 : Fin 228)
    7 (by decide)
  have mem87 := stepCover_mem (86 : Fin 228) true false 8
    states86 states87 (P7 86) (P7 87)
    cover86 mem86 edge86 zero87

  have edge87 := right228_short_prefix_edge R 0 7 h hw7
    (by decide) (87 : Fin 228)
  change ShortPrefixEdge false false 16 (P7 87) (P7 88) at edge87
  have zero88 := actual_take_rank_zero R h hw3 (88 : Fin 228)
    7 (by decide)
  have mem88 := stepCover_mem (87 : Fin 228) false false 16
    states87 states88 (P7 87) (P7 88)
    cover87 mem87 edge87 zero88

  have edge88 := right228_short_prefix_edge R 0 7 h hw7
    (by decide) (88 : Fin 228)
  change ShortPrefixEdge true false 14 (P7 88) (P7 89) at edge88
  have zero89 := actual_take_rank_zero R h hw3 (89 : Fin 228)
    7 (by decide)
  have mem89 := stepCover_mem (88 : Fin 228) true false 14
    states88 states89 (P7 88) (P7 89)
    cover88 mem88 edge88 zero89

  have edge89 := right228_short_prefix_edge R 0 7 h hw7
    (by decide) (89 : Fin 228)
  change ShortPrefixEdge false false 10 (P7 89) (P7 90) at edge89
  have zero90 := actual_take_rank_zero R h hw3 (90 : Fin 228)
    7 (by decide)
  have mem90 := stepCover_mem (89 : Fin 228) false false 10
    states89 states90 (P7 89) (P7 90)
    cover89 mem89 edge89 zero90

  have edge90 := right228_short_prefix_edge R 0 7 h hw7
    (by decide) (90 : Fin 228)
  change ShortPrefixEdge true false 2 (P7 90) (P7 91) at edge90
  have zero91 := actual_take_rank_zero R h hw3 (91 : Fin 228)
    7 (by decide)
  have mem91 := stepCover_mem (90 : Fin 228) true false 2
    states90 states91 (P7 90) (P7 91)
    cover90 mem90 edge90 zero91

  have edge91 := right228_short_prefix_edge R 0 7 h hw7
    (by decide) (91 : Fin 228)
  change ShortPrefixEdge false true 4 (P7 91) (P6 92) at edge91
  have zero92 := actual_take_rank_zero R h hw3 (92 : Fin 228)
    6 (by decide)
  have mem92 := stepCover_mem (91 : Fin 228) false true 4
    states91 states92 (P7 91) (P6 92)
    cover91 mem91 edge91 zero92

  have edge92 := right228_short_prefix_edge R 0 6 h hw6
    (by decide) (92 : Fin 228)
  change ShortPrefixEdge true false 8 (P6 92) (P6 93) at edge92
  have zero93 := actual_take_rank_zero R h hw3 (93 : Fin 228)
    6 (by decide)
  have mem93 := stepCover_mem (92 : Fin 228) true false 8
    states92 states93 (P6 92) (P6 93)
    cover92 mem92 edge92 zero93

  have edge93 := right228_short_prefix_edge R 0 6 h hw6
    (by decide) (93 : Fin 228)
  change ShortPrefixEdge false false 16 (P6 93) (P6 94) at edge93
  have zero94 := actual_take_rank_zero R h hw3 (94 : Fin 228)
    6 (by decide)
  have mem94 := stepCover_mem (93 : Fin 228) false false 16
    states93 states94 (P6 93) (P6 94)
    cover93 mem93 edge93 zero94

  have edge94 := right228_short_prefix_edge R 0 6 h hw6
    (by decide) (94 : Fin 228)
  change ShortPrefixEdge true false 14 (P6 94) (P6 95) at edge94
  have zero95 := actual_take_rank_zero R h hw3 (95 : Fin 228)
    6 (by decide)
  have mem95 := stepCover_mem (94 : Fin 228) true false 14
    states94 states95 (P6 94) (P6 95)
    cover94 mem94 edge94 zero95

  have edge95 := right228_short_prefix_edge R 0 6 h hw6
    (by decide) (95 : Fin 228)
  change ShortPrefixEdge false false 10 (P6 95) (P6 96) at edge95
  have zero96 := actual_take_rank_zero R h hw3 (96 : Fin 228)
    6 (by decide)
  have mem96 := stepCover_mem (95 : Fin 228) false false 10
    states95 states96 (P6 95) (P6 96)
    cover95 mem95 edge95 zero96

  have edge96 := right228_short_prefix_edge R 0 6 h hw6
    (by decide) (96 : Fin 228)
  change ShortPrefixEdge true false 2 (P6 96) (P6 97) at edge96
  have zero97 := actual_take_rank_zero R h hw3 (97 : Fin 228)
    6 (by decide)
  have mem97 := stepCover_mem (96 : Fin 228) true false 2
    states96 states97 (P6 96) (P6 97)
    cover96 mem96 edge96 zero97

  have edge97 := right228_short_prefix_edge R 0 6 h hw6
    (by decide) (97 : Fin 228)
  change ShortPrefixEdge false false 4 (P6 97) (P6 98) at edge97
  have zero98 := actual_take_rank_zero R h hw3 (98 : Fin 228)
    6 (by decide)
  have mem98 := stepCover_mem (97 : Fin 228) false false 4
    states97 states98 (P6 97) (P6 98)
    cover97 mem97 edge97 zero98

  have edge98 := right228_short_prefix_edge R 0 6 h hw6
    (by decide) (98 : Fin 228)
  change ShortPrefixEdge true true 8 (P6 98) (P5 99) at edge98
  have zero99 := actual_take_rank_zero R h hw3 (99 : Fin 228)
    5 (by decide)
  have mem99 := stepCover_mem (98 : Fin 228) true true 8
    states98 states99 (P6 98) (P5 99)
    cover98 mem98 edge98 zero99

  have edge99 := right228_short_prefix_edge R 0 5 h hw5
    (by decide) (99 : Fin 228)
  change ShortPrefixEdge false false 16 (P5 99) (P5 100) at edge99
  have zero100 := actual_take_rank_zero R h hw3 (100 : Fin 228)
    5 (by decide)
  have mem100 := stepCover_mem (99 : Fin 228) false false 16
    states99 states100 (P5 99) (P5 100)
    cover99 mem99 edge99 zero100

  simp only [states100,List.not_mem_nil] at mem100

theorem right228_phase85_prefix44691415_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (a85 : coeff (R 85) 0=4) (b85 : coeff (R 85) 1=4)
    (c85 : coeff (R 85) 2=6) (d85 : coeff (R 85) 3=9)
    (f85 : coeff (R 85) 4=14) (s85 : coeff (R 85) 5=15) : False := by
  have hw7 :=
    N76RightPhaseEightyFivePrefix446914WidthSeven.right228_phase85_prefix446914_width_seven
      R h a85 b85 c85 d85 f85
  have hw6 (t : Fin 228) : 6≤(R t).length :=
    Nat.le_trans (by decide : 6≤7) (hw7 t)
  obtain ⟨_width,_one85,a86,b86,c86,d86,f86⟩ :=
    N76RightPhaseEightySixPrefix88139FifthSmallCut.right228_phase85_prefix446914_necessary_shape
      R h a85 b85 c85 d85 f85
  have zero85 :=
    (N76RightPhaseEightySixPrefix881399Sixth121617Cut.right228_phase85_prefix446914_sixth151718_carries
      R h a85 b85 c85 d85 f85).1 s85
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
  have s86 : coeff (R 86) 5=11 := by
    simpa [lowJointValue,lowPairValue,s85,zero85] using (congrArg Prod.snd out86).symm
  exact right228_phase86_prefix88139911_impossible
    R h hw7 a86 b86 c86 d86 f86 s86

theorem right228_phase85_prefix446914_sixth_options
    (R : Nat → List Nat) (h : Right228 R 0)
    (a85 : coeff (R 85) 0=4) (b85 : coeff (R 85) 1=4)
    (c85 : coeff (R 85) 2=6) (d85 : coeff (R 85) 3=9)
    (f85 : coeff (R 85) 4=14) :
    (coeff (R 85) 5=14 ∨ coeff (R 85) 5=16 ∨ coeff (R 85) 5=17) ∧
    (coeff (R 85) 5=17 →
      exitCarry ((R 85).drop 6).reverse (tableFrame 9).highIn=0) := by
  have lower :=
    N76RightPhaseEightySixPrefix881399SixthSmallCut.right228_phase85_prefix446914_sixth_lower
      R h a85 b85 c85 d85 f85
  have bounded85 : bounded (R 85) := by
    intro x hx
    exact (h 85 (by decide)).1 x (by simp [hx])
  have upper : coeff (R 85) 5≤18 := bounded_coeff (R 85) bounded85 5
  have not15 : coeff (R 85) 5≠15 := by
    intro s85
    exact right228_phase85_prefix44691415_impossible R h a85 b85 c85 d85 f85 s85
  have not18 : coeff (R 85) 5≠18 := by
    intro s85
    exact N76RightPhaseEightyFivePrefix44691418Cut.right228_phase85_prefix44691418_impossible
      R h a85 b85 c85 d85 f85 s85
  refine ⟨sixth_survivors (coeff (R 85) 5) lower upper not15 not18,?_⟩
  exact (N76RightPhaseEightySixPrefix881399Sixth121617Cut.right228_phase85_prefix446914_sixth151718_carries
    R h a85 b85 c85 d85 f85).2.1

#print axioms right228_phase86_prefix88139911_impossible
#print axioms right228_phase85_prefix44691415_impossible
#print axioms right228_phase85_prefix446914_sixth_options
end N76RightPhaseEightyFivePrefix446914SixthOptions
