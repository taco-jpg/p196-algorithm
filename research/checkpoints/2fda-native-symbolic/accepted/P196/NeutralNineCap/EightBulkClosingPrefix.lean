import P196.NeutralNineCap.Moving
import P196.N152CarrySeparation.RepairedUniform

/-! Reflected reuse of the existing non-nine carry theorem with c=0.
The low pad is exactly0, not9. The pure-nine exception is handled by the
existing replicate normalizer formulas; no first-defect induction is added. -/
namespace NeutralNineCap.EightBulkClosingPrefix
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.RepairedUniform
open N76UniformCapGluing

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private def zeroWindow (P : List Nat) (J : Nat) : List Nat :=
  window P 1 0 [0] [J] []

private theorem zero_window_length (P : List Nat) (J : Nat) :
    (zeroWindow P J).length=P.length+1 := by
  simp [zeroWindow,window,digits_length,Nat.add_comm]

private theorem zero_window_reverse (P : List Nat) (J : Nat) :
    (zeroWindow P J).reverse=window P.reverse 0 1 [J] [0] [] := by
  simp only [zeroWindow,window,List.append_nil,List.reverse_reverse]
  rw [List.reverse_zipWith (by simp [digits_length,Nat.add_comm])]
  simp only [List.reverse_append,List.reverse_reverse,List.reverse_cons,
    List.reverse_nil,List.nil_append,List.singleton_append]
  rw [List.zipWith_comm]
  simp only [Nat.add_comm]

private def reflectedFrame (J : Nat) : CapFrame :=
  ⟨0,1,0,[J],[0],[],true,true,[J],[0],[],true,true,[],[]⟩

private theorem collared_reflection (P : List Nat) (J : Nat)
    (hP : exitCarry P 1=1) :
    frameWindow (reflectedFrame J) ([9,9]++P.reverse)=
      [9,9]++(zeroWindow P J).reverse := by
  have hlo : digits ([9,9]++P.reverse) 0=[9,9]++digits P.reverse 0 := by
    simp [digits]
  have hhi : (digits ([9,9]++P.reverse).reverse 1).reverse=
      [0,0]++(digits P 1).reverse := by
    simp [List.reverse_append,digits_append,hP,digits]
  rw [zero_window_reverse]
  simp only [frameWindow,reflectedFrame,ite_self,window,List.append_nil,
    List.reverse_reverse]
  change List.zipWith (fun a b : Nat => a+b)
    (digits ([9,9]++P.reverse) 0++[J])
    ([0]++(digits ([9,9]++P.reverse).reverse 1).reverse)=
    [9,9]++List.zipWith (fun a b : Nat => a+b)
      (digits P.reverse 0++[J]) ([0]++(digits P 1).reverse)
  rw [hlo,hhi]
  rfl

private theorem zero_nines (n J : Nat) :
    zeroWindow (List.replicate n 9) J=J::List.replicate n 9 := by
  have hlo := digits_rep 9 1 n (by decide)
  have hhi := digits_rep 9 0 n (by decide)
  have hslide : List.replicate n 0++[0]=0::List.replicate n 0 := by
    simpa only [List.append_nil] using rep_slide 0 n []
  simp only [zeroWindow,window,List.append_nil,List.reverse_replicate,
    hlo,hhi,Nat.reduceAdd,Nat.reduceMod,List.reverse_replicate]
  rw [hslide]
  simp only [List.singleton_append,List.zipWith_cons_cons,
    List.zipWith_replicate',Nat.zero_add]

/-- An actual source prefix exit1 forces exit0 for its exact zero-pad
window with reverse inlet0 and a decimal high pad. The target may be one
cell longer. All-nines is evaluated by the existing replicate formulas. -/
theorem one_prefix_zero_window_exit_zero (P : List Nat) (J : Nat)
    (hP : bounded P) (hone : exitCarry P 1=1) (hJ : J≤9)
    (hW : bounded (window P 1 0 [0] [J] [])) :
    exitCarry (window P 1 0 [0] [J] []) 0=0 := by
  change exitCarry (zeroWindow P J) 0=0
  by_cases hpure : P=List.replicate P.length 9
  · have hw : zeroWindow P J=J::List.replicate P.length 9 := by
      calc
        zeroWindow P J=zeroWindow (List.replicate P.length 9) J :=
          congrArg (fun L => zeroWindow L J) hpure
        _=J::List.replicate P.length 9 := zero_nines P.length J
    have hj : J/10=0 := Nat.div_eq_of_lt (by omega)
    rw [hw]
    simp only [exitCarry,Nat.add_zero,hj]
    exact exit_rep 9 0 P.length (by decide)
  · have hnonnine : P.reverse≠List.replicate P.reverse.length 9 := by
      intro he
      apply hpure
      simpa only [List.reverse_reverse,List.reverse_replicate,List.length_reverse]
        using congrArg List.reverse he
    have htarget : bounded (zeroWindow P J).reverse := by
      intro a ha
      exact hW a (List.mem_reverse.mp ha)
    have hlen : P.reverse.length≤(zeroWindow P J).reverse.length := by
      simp only [List.length_reverse,zero_window_length]
      omega
    have hlocal : Accept (reflectedFrame J) ([9,9]++P.reverse)
        ([9,9]++(zeroWindow P J).reverse) := by
      refine ⟨?_,?_,?_,?_⟩
      · intro a ha
        simp only [List.mem_append,List.mem_cons,List.mem_nil_iff,or_false] at ha
        rcases ha with h9|hrest
        · rcases h9 with h9|h9 <;> omega
        · exact hP a (List.mem_reverse.mp hrest)
      · simp only [reflectedFrame,ite_self]
      · simpa only [reflectedFrame,List.nil_append,List.append_nil] using
          collared_reflection P J hone
      · simp only [reflectedFrame,ite_self]
    have hlocal' : Accept (rightFrame (reflectedFrame J) 0 (9*0) 9)
        ([9,9]++P.reverse) ([9,9]++(zeroWindow P J).reverse) := by
      change Accept (reflectedFrame J) ([9,9]++P.reverse)
        ([9,9]++(zeroWindow P J).reverse)
      exact hlocal
    have hf := NeutralNineCap.accepted_nonnine_carry_flip_le
      (reflectedFrame J) 0 0 P.reverse (zeroWindow P J).reverse
      (by decide) (by change (1 : Nat)≤1; decide) (by decide) (by rfl) (by rfl)
      hlen htarget hnonnine hlocal'
    simpa only [List.reverse_reverse] using hf

#print axioms one_prefix_zero_window_exit_zero
end NeutralNineCap.EightBulkClosingPrefix
