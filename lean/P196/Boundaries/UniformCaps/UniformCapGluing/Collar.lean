import P196.Boundaries.UniformCaps.UniformCapGluing.Core

namespace N76UniformCapGluing
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.RepairedUniform

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- A two-cell constant collar resets each binary incoming carry and exposes
one already stabilized digit at the synthetic join. -/
theorem collar_interfaces (f : CapFrame) (P R : List Nat) (u c d : Nat)
    (hf : Shape f) (hP : bounded P) (hR : bounded R)
    (hc : c ≤ 1) (hreset : ∀ b, b ≤ 1 → (u+b)/10 = c)
    (hd : (u+c)%10 = d) :
    exitCarry (P++[u,u]) f.lowIn = c ∧
    exitCarry ([u,u]++R).reverse f.highIn = c ∧
    (∃ D, digits ([u,u]++R) c = d::D) ∧
    (∃ E, (digits ([u,u]++R).reverse f.highIn).reverse = d::E) := by
  have hself := hreset c hc
  have hpl := exit_bound P f.lowIn hf.lowIn hP
  have hrr : bounded R.reverse := by simpa only [bounded,List.mem_reverse] using hR
  have hrh := exit_bound R.reverse f.highIn hf.highIn hrr
  have hpr := hreset (exitCarry P f.lowIn) hpl
  have hrr := hreset (exitCarry R.reverse f.highIn) hrh
  refine ⟨?_,?_,?_,?_⟩
  · simp only [exit_append,exitCarry,hpr,hself]
  · simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.singleton_append,exit_append,exitCarry,hrr,hself]
  · refine ⟨d::digits R c,?_⟩
    simp only [List.cons_append,List.nil_append,digits,hself,hd]
  · refine ⟨(u+exitCarry R.reverse f.highIn)%10 :: (digits R.reverse f.highIn).reverse,?_⟩
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.singleton_append,digits_append,exit_append,exitCarry,digits,hrr,hself,hd,List.append_nil,List.cons_append]

/-- Four collar cells plus n inserted uniform cells form one ordinary word. -/
theorem collar_join_eq (P R : List Nat) (u n : Nat) :
    (P++[u,u]) ++ List.replicate n u ++ ([u,u]++R) =
      P ++ List.replicate (n+4) u ++ R := by
  have hn : n+4 = 2+n+2 := by omega
  rw [hn,← List.replicate_append_replicate,← List.replicate_append_replicate]
  simp only [List.replicate_succ,List.replicate_zero,List.nil_append,List.append_nil,
    List.append_assoc,List.cons_append]

/-- Compatible accepted two-cell caps glue for every uniform length at least
four, with no bounded-horizon premise and no replacement of a physical guard. -/
theorem collar_accept (f : CapFrame) (P R P' R' : List Nat) (u c d n : Nat)
    (hf : Shape f) (hu : u ≤ 18)
    (hreset : ∀ b, b ≤ 1 → (u+b)/10 = c) (hd : (u+c)%10 = d)
    (hleft : Accept (leftFrame f c d (d+d)) (P++[u,u]) (P'++[d+d,d+d]))
    (hright : Accept (rightFrame f c d (d+d)) ([u,u]++R) ([d+d,d+d]++R')) :
    Accept f (P ++ List.replicate (n+4) u ++ R)
      (P' ++ List.replicate (n+4) (d+d) ++ R') := by
  have hc : c ≤ 1 := by have h := hreset 0 (by decide); omega
  have hP : bounded P := by
    intro x hx
    exact hleft.1 x (List.mem_append_left [u,u] hx)
  have hR : bounded R := by
    intro x hx
    exact hright.1 x (List.mem_append_right [u,u] hx)
  obtain ⟨hA,hB,hDR,hHR⟩ := collar_interfaces f P R u c d hf hP hR hc hreset hd
  have h := accept_join f (P++[u,u]) ([u,u]++R) (P'++[d+d,d+d])
    ([d+d,d+d]++R') u c d n hf hu hA hB (hreset c hc) hd hDR hHR
    ⟨(d+d)::R',rfl⟩ hleft hright
  simpa only [collar_join_eq] using h

#print axioms collar_interfaces
#print axioms collar_accept
end N76UniformCapGluing
