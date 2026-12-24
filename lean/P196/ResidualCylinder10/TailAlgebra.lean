import P196.ResidualCylinder10.Prefix

namespace P196ResidualCylinder10
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def phaseZeroRightFrame : CapFrame :=
  ⟨0,1,0,[0],[2],[],true,true,[1],[2],[],true,true,[],[5]⟩

theorem phase_zero_frame : capFrame 0 = phaseZeroRightFrame := by
  unfold capFrame
  simp only [Nat.zero_mod,N76LiteralBridge.frame0_eq]
  rfl

/-- At the original phase-zero right boundary, replacing terminal four
by thirteen after a coefficient one preserves the complete raw window.
The prefix is arbitrary and retains both actual normalization streams. -/
theorem phase_zero_tail_raw (P : List Nat) (hP : bounded P) :
    frameWindow phaseZeroRightFrame (P++[1,4]) =
      frameWindow phaseZeroRightFrame (P++[1,13]) := by
  have hc : exitCarry P 0 ≤ 1 := exit_bound P 0 (by decide) hP
  have hdiv : (1+exitCarry P 0)/10=0 := by omega
  have hmod : (1+exitCarry P 0)%10=1+exitCarry P 0 := by omega
  have hlo4 : digits (P++[1,4]) 0 = digits P 0 ++ [1+exitCarry P 0,4] := by
    simp [digits_append,digits,hdiv,hmod]
  have hlo13 : digits (P++[1,13]) 0 = digits P 0 ++ [1+exitCarry P 0,3] := by
    simp [digits_append,digits,hdiv,hmod]
  have hex4 : exitCarry (P++[1,4]) 0=0 := by
    simp [exit_append,exitCarry,hdiv]
  have hex13 : exitCarry (P++[1,13]) 0=1 := by
    simp [exit_append,exitCarry,hdiv]
  have hhi4 : (digits (P++[1,4]).reverse 1).reverse =
      (digits P.reverse 0).reverse ++ [1,5] := by
    simp [List.reverse_append,digits_append,digits,exitCarry]
  have hhi13 : (digits (P++[1,13]).reverse 1).reverse =
      (digits P.reverse 0).reverse ++ [2,4] := by
    simp [List.reverse_append,digits_append,digits,exitCarry]
  have hlen : (digits P 0 ++ [1+exitCarry P 0]).length =
      ([2]++(digits P.reverse 0).reverse).length := by
    simp [digits_length]
  have h4 := zip_uniform_join (digits P 0 ++ [1+exitCarry P 0])
    ([2]++(digits P.reverse 0).reverse) [4,0] [1,5] 0 0 hlen
  have h13 := zip_uniform_join (digits P 0 ++ [1+exitCarry P 0])
    ([2]++(digits P.reverse 0).reverse) [3,1] [2,4] 0 0 hlen
  simp only [List.replicate_zero,List.nil_append,List.append_nil,
    List.zipWith_cons_cons,List.zipWith_nil_right,Nat.reduceAdd] at h4 h13
  simp only [frameWindow,phaseZeroRightFrame,hex4,hex13,window,
    ite_self,↓reduceIte,hlo4,hlo13,hhi4,hhi13,List.append_assoc]
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using h4.trans h13.symm

/-- The complete Boolean acceptance predicate also agrees; the source
bounds and both physical guards are retained. -/
theorem phase_zero_tail_acceptB (P Z : List Nat) (hP : bounded P) :
    acceptB phaseZeroRightFrame (P++[1,4]) Z =
      acceptB phaseZeroRightFrame (P++[1,13]) Z := by
  have hAll : P.all (fun x => decide (x≤18))=true := by
    apply List.all_eq_true.mpr
    intro x hx
    exact decide_eq_true_eq.mpr (hP x hx)
  unfold acceptB
  rw [phase_zero_tail_raw P hP]
  simp [phaseZeroRightFrame,List.all_append,hAll]

#print axioms phase_zero_frame
#print axioms phase_zero_tail_raw
#print axioms phase_zero_tail_acceptB
end P196ResidualCylinder10
