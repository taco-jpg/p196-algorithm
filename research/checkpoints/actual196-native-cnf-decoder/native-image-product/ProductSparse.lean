import ProductCheck
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.ProductTest
open Agent107.FoldedTransducer Agent107.FoldedDFA
open NativeVendor
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
variable {N K : Nat}
def rowArc (M : DFA N) (a : Fin N) (q : Nat) (r : Nat × Nat) : Option (Nat × Node N) :=
  if h : r.1 < 45 then some (r.2,.row ⟨r.1,h⟩ (M.step a q)) else none
def outgoing (M : DFA N) : Node N → List (Nat × Node N)
  | .row i a =>
    ((List.finRange 19).flatMap fun q => (stepRows i.val q.val).filterMap (rowArc M a q.val)) ++
    ((List.finRange 19).filterMap fun o => if finish M i a (some o.val) none then some (o.val,.extra) else none) ++
    (if i.val = 0 then [(7,.seven)] else [])
  | _ => []
theorem outgoing_iff (M : DFA N) (o : Nat) (a b : Node N) :
    (o,b) ∈ outgoing M a ↔ move M o a b = true := by
  cases a with
  | extra => simp [outgoing,move]
  | seven => simp [outgoing,move]
  | row i a =>
    constructor
    · intro h
      simp only [outgoing,List.mem_append] at h
      rcases h with (h|h)|h
      · obtain ⟨q,_,arcs⟩ := List.mem_flatMap.mp h
        obtain ⟨r,hr,he⟩ := List.mem_filterMap.mp arcs
        unfold rowArc at he
        split at he
        next hj =>
          simp only [Option.some.injEq,Prod.mk.injEq] at he
          rcases he with ⟨rfl,rfl⟩
          exact List.any_eq_true.mpr ⟨q,inRange _,decide_eq_true ⟨rfl,hr⟩⟩
        next _ => contradiction
      · obtain ⟨q,_,he⟩ := List.mem_filterMap.mp h
        split at he
        next hh =>
          simp only [Option.some.injEq,Prod.mk.injEq] at he
          rcases he with ⟨rfl,rfl⟩
          exact hh
        next _ => contradiction
      · split at h
        next hi =>
          simp only [List.mem_singleton,Prod.mk.injEq] at h
          rcases h with ⟨rfl,rfl⟩
          exact decide_eq_true ⟨hi,rfl⟩
        next _ => simp at h
    · intro h
      simp only [outgoing]
      cases b with
      | row j b =>
        obtain ⟨q,_,he⟩ := List.any_eq_true.mp h
        obtain ⟨hd,hr⟩ : M.step a q.val = b ∧ (j.val,o) ∈ stepRows i.val q.val := of_decide_eq_true he
        apply List.mem_append_left
        apply List.mem_append_left
        exact List.mem_flatMap.mpr ⟨q,inRange _,List.mem_filterMap.mpr ⟨(j.val,o),hr,by simp [rowArc,j.isLt,hd]⟩⟩
      | extra =>
        have hf : finish M i a (some o) none = true := h
        apply List.mem_append_left
        apply List.mem_append_right
        exact List.mem_filterMap.mpr ⟨⟨o,move_lt M o (.row i a) .extra h⟩,inRange _,by simp [hf]⟩
      | seven =>
        obtain ⟨hi,ho⟩ : i.val = 0 ∧ o = 7 := of_decide_eq_true h
        exact List.mem_append_right _ (by simp [hi,ho])
def successors (M : DFA N) (P : DFA K) (a : Cell N K) : List (Cell N K) :=
  (outgoing M a.1).map fun (q,b) => (b,P.step a.2 q)
theorem successors_iff (M : DFA N) (P : DFA K) (a b : Cell N K) :
    b ∈ successors M P a ↔ edge M P a b = true := by
  rw [edge_iff]
  constructor
  · intro h
    obtain ⟨⟨q,v⟩,hm,he⟩ := List.mem_map.mp h
    have h1 : v = b.1 := congrArg Prod.fst he
    have h2 : P.step a.2 q = b.2 := congrArg Prod.snd he
    subst v
    exact ⟨q,(outgoing_iff M q _ _).1 hm,h2⟩
  · rintro ⟨q,hm,he⟩
    exact List.mem_map.mpr ⟨(q,b.1),(outgoing_iff M q _ _).2 hm,Prod.ext rfl he⟩
#print axioms outgoing_iff
#print axioms successors_iff
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.ProductTest
