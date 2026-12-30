import P196.InterfaceDynamics.MultibandSafety.StateBound

/-! Complete finite enumerations of the literal exterior, interface and
center trims. No maximal-trim convention is imposed. -/

namespace PaperMultiBandSafety

open Agent109 PaperMultiBand

def exteriorOptions (a g : Nat) (B B' : Word) : List Nat :=
  (List.range (B.length+2)).filter (fun j=>
    decide (rawExterior a B g=B'++List.replicate j (phase a)))

theorem mem_exteriorOptions (a g j : Nat) (B B' : Word) :
    j∈exteriorOptions a g B B' ↔ rawExterior a B g=B'++List.replicate j (phase a) := by
  simp only [exteriorOptions,List.mem_filter,List.mem_range,decide_eq_true_eq]
  constructor
  · exact And.right
  · intro h
    have he := literal_exterior_length a g j B B' h
    exact ⟨by omega,h⟩

def pairOptions (N : Nat) : List (Nat × Nat) :=
  (List.range N).flatMap (fun a=>(List.range N).map (fun b=>(a,b)))

theorem mem_pairOptions (N a b : Nat) : (a,b)∈pairOptions N ↔ a<N ∧ b<N := by
  simp only [pairOptions,List.mem_flatMap,List.mem_map,List.mem_range,Prod.mk.injEq]
  constructor
  · rintro ⟨x,hx,y,hy,hxa,hyb⟩
    exact ⟨hxa ▸ hx,hyb ▸ hy⟩
  · rintro ⟨ha,hb⟩
    exact ⟨a,ha,b,hb,rfl,rfl⟩

def interfaceOptions (a b g : Nat) (A A' : Word) : List (Nat × Nat) :=
  (pairOptions (A.length+3)).filter (fun p=>
    decide (rawInterior a b A g=List.replicate p.1 (phase a)++A'++List.replicate p.2 (phase b)))

theorem mem_interfaceOptions (a b g α β : Nat) (A A' : Word) (hg : g≤1) :
    (α,β)∈interfaceOptions a b g A A' ↔
      rawInterior a b A g=List.replicate α (phase a)++A'++List.replicate β (phase b) := by
  simp only [interfaceOptions,List.mem_filter,decide_eq_true_eq,mem_pairOptions]
  constructor
  · exact And.right
  · intro h
    have he := literal_interface_length a b g α β A A' hg h
    exact ⟨⟨by omega,by omega⟩,h⟩

def centerOptions (a g : Nat) (C C' : Word) : List Nat :=
  (List.range (C.length+3)).filter (fun k=>
    decide (rawCenter a C g=List.replicate k (phase a)++C'++List.replicate k (phase a)))

theorem mem_centerOptions (a g k : Nat) (C C' : Word) (hg : g≤1) :
    k∈centerOptions a g C C' ↔
      rawCenter a C g=List.replicate k (phase a)++C'++List.replicate k (phase a) := by
  simp only [centerOptions,List.mem_filter,List.mem_range,decide_eq_true_eq]
  constructor
  · exact And.right
  · intro h
    have he := literal_center_length a g k C C' hg h
    exact ⟨by omega,h⟩

theorem capped_trim_bounds (H a b g j α β k : Nat) (B B' A A' C C' : Word)
    (hB : B.length≤H) (hA : A.length≤H) (hC : C.length≤H) (hg : g≤1)
    (he : j∈exteriorOptions a g B B')
    (hi : (α,β)∈interfaceOptions a b g A A')
    (hc : k∈centerOptions b g C C') :
    j≤H+1 ∧ α+β≤H+2 ∧ 2*k≤H+2 := by
  have he' := literal_exterior_length a g j B B' ((mem_exteriorOptions _ _ _ _ _).mp he)
  have hi' := literal_interface_length a b g α β A A' hg ((mem_interfaceOptions _ _ _ _ _ _ _ hg).mp hi)
  have hc' := literal_center_length b g k C C' hg ((mem_centerOptions _ _ _ _ _ hg).mp hc)
  omega

end PaperMultiBandSafety
