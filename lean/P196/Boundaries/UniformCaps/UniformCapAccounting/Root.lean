import P196.Boundaries.UniformCaps.UniformCapAccounting.Charge
import P196.Boundaries.UniformCaps.UniformCapGluing.Collar

namespace N76UniformCapAccounting

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge Agent2Exterior PaperMod11

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem shape74 : Shape (tableFrame 74) := by constructor <;> decide
private theorem shape75 : Shape (tableFrame 75) := by constructor <;> decide

theorem right74_charge (u c d v : Nat) (Q Z : List Nat)
    (hc : c ≤ 1) (hreset : ∀ b, b ≤ 1 → (u+b)/10=c)
    (hlen : Q.length=Z.length)
    (h : Accept (rightFrame (tableFrame 74) c d v) ([u,u]++Q) ([v,v]++Z)) :
    alternatingSum Z % 11 = ((d:Int)-paritySign Q.length) % 11 := by
  let X := [u,u]++Q
  have hQ : bounded Q := by
    intro x hx
    exact h.1 x (List.mem_append_right [u,u] hx)
  have hx := (collar_interfaces (tableFrame 74) [] Q u c ((u+c)%10)
    shape74 (by simp [bounded]) hQ hc hreset rfl).2.1
  change exitCarry X.reverse 1=c at hx
  have he : exitCarry X c ≤ 1 := exit_bound X c hc h.1
  have hpad : (if exitCarry X c=0 then [0] else [1])=[exitCarry X c] := by
    have hb : exitCarry X c=0 ∨ exitCarry X c=1 := by omega
    rcases hb with hb | hb <;> simp [hb]
  have hf : rightFrame (tableFrame 74) c d v =
      (⟨c,1,0,[0],[d],[],true,true,[1],[d],[],true,true,[],[2]⟩ : CapFrame) := rfl
  have hwin := h.2.2.1
  rw [hf] at hwin
  change window X c 1 (if exitCarry X c=0 then [0] else [1])
    (if exitCarry X.reverse 1=0 then [d] else [d])
    (if exitCarry X c=0 then [] else []) = []++([v,v]++Z)++[2] at hwin
  simp only [ite_self,hpad,List.nil_append] at hwin
  have hw := window_charge X [exitCarry X c] [d] [] c 1 (by simp)
  rw [hwin,hx] at hw
  simp only [X,alternatingSum_append,alternatingSum,List.length_append,
    List.length_cons,List.length_nil,paritySign_add,paritySign,Int.sub_zero,Int.sub_self,
    Int.neg_neg,Int.one_mul,Int.zero_add,Int.add_zero,Int.mul_zero,
    Int.zero_mul,Int.neg_mul,Int.mul_one] at hw
  have hs := paritySign_cases Q.length
  rw [← hlen] at hw
  rcases hs with hs | hs <;> simp only [hs,Int.one_mul,Int.neg_mul] at hw ⊢ <;> omega

theorem right75_charge (u c d v : Nat) (Q Z : List Nat)
    (hc : c ≤ 1) (hreset : ∀ b, b ≤ 1 → (u+b)/10=c)
    (h : Accept (rightFrame (tableFrame 75) c d v) ([u,u]++Q) ([v,v]++Z)) :
    alternatingSum Z % 11 =
      ((v:Int)-2*alternatingSum Q-2*(c:Int)-4*paritySign Q.length) % 11 := by
  let X := [u,u]++Q
  have hQ : bounded Q := by
    intro x hx
    exact h.1 x (List.mem_append_right [u,u] hx)
  have hx := (collar_interfaces (tableFrame 75) [] Q u c ((u+c)%10)
    shape75 (by simp [bounded]) hQ hc hreset rfl).2.1
  change exitCarry X.reverse 0=c at hx
  have he : exitCarry X c ≤ 1 := exit_bound X c hc h.1
  have hpad : (if exitCarry X c=0 then [2] else [3])=[2+exitCarry X c] := by
    have hb : exitCarry X c=0 ∨ exitCarry X c=1 := by omega
    rcases hb with hb | hb <;> simp [hb]
  have hf : rightFrame (tableFrame 75) c d v =
      (⟨c,0,1,[2],[],[2],true,true,[3],[],[2],true,true,[v],[]⟩ : CapFrame) := rfl
  have hwin := h.2.2.1
  rw [hf] at hwin
  change window X c 0 (if exitCarry X c=0 then [2] else [3])
    (if exitCarry X.reverse 0=0 then [] else [])
    (if exitCarry X c=0 then [2] else [2]) = [v]++([v,v]++Z)++[] at hwin
  simp only [ite_self,hpad,List.append_nil] at hwin
  have hw := window_charge X [2+exitCarry X c] [] [2] c 0 (by simp)
  rw [hwin,hx] at hw
  simp only [X,alternatingSum_append,alternatingSum,List.length_append,
    List.length_cons,List.length_nil,paritySign_add,paritySign,Int.sub_zero,Int.sub_self,
    Int.neg_neg,Int.one_mul,Int.zero_add,Int.add_zero,Int.mul_zero,
    Int.zero_mul,Int.neg_mul,Int.mul_one,Int.ofNat_add] at hw
  have hs := paritySign_cases Q.length
  rcases hs with hs | hs <;> simp only [hs,Int.one_mul,Int.neg_mul] at hw ⊢ <;> omega

#print axioms right74_charge
#print axioms right75_charge
end N76UniformCapAccounting
