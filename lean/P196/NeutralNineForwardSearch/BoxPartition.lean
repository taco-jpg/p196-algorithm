import P196.NeutralNineForwardSearch.Box

/-! Exact proof batching for Cartesian boxes; no Boolean result is assumed. -/
namespace NeutralNineForwardSearch.BoxPartition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem fits_split (Q : List Nat) (pre : List (List Nat))
    (A B : List Nat) (post : List (List Nat)) :
    FitsBox Q (pre ++ (A++B)::post) →
      FitsBox Q (pre ++ A::post) ∨ FitsBox Q (pre ++ B::post) := by
  induction pre generalizing Q with
  | nil =>
    cases Q with
    | nil => intro h; exact False.elim h
    | cons x Q =>
      intro h
      rcases h with ⟨hx,hQ⟩
      rcases List.mem_append.mp hx with hA | hB
      · exact Or.inl ⟨hA,hQ⟩
      · exact Or.inr ⟨hB,hQ⟩
  | cons D pre ih =>
    cases Q with
    | nil => intro h; exact False.elim h
    | cons x Q =>
      intro h
      rcases h with ⟨hx,hQ⟩
      rcases ih Q hQ with hA | hB
      · exact Or.inl ⟨hx,hA⟩
      · exact Or.inr ⟨hx,hB⟩

theorem rejected_split (pre : List (List Nat))
    (A B : List Nat) (post : List (List Nat))
    (hA : boxRejected (pre ++ A::post)=true)
    (hB : boxRejected (pre ++ B::post)=true) :
    boxRejected (pre ++ (A++B)::post)=true := by
  unfold boxRejected
  apply List.all_eq_true.mpr
  intro Q hQ
  have hf := (mem_boxWords Q (pre ++ (A++B)::post)).mp hQ
  rcases fits_split Q pre A B post hf with ha | hb
  · exact (List.all_eq_true.mp hA) Q
      ((mem_boxWords Q (pre ++ A::post)).mpr ha)
  · exact (List.all_eq_true.mp hB) Q
      ((mem_boxWords Q (pre ++ B::post)).mpr hb)

#print axioms fits_split
#print axioms rejected_split
end NeutralNineForwardSearch.BoxPartition
