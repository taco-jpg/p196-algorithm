import P196.InterfaceDynamics.Multiband.Charges

/-! Literal trims, their exact run-length translations, and the complete
ordinary step theorem after redistribution. No maximal-trim assumption. -/

namespace PaperMultiBand

open Agent109

theorem merge_replicate_prefix (m n a : Nat) (W : Word) :
    List.replicate m a ++ (List.replicate n a ++ W) = List.replicate (m + n) a ++ W := by
  rw [← List.append_assoc, List.replicate_append_replicate]

theorem wrap_redistribute (A B C D : Word) (a b α β κ n n' : Nat)
    (hA : A = List.replicate α a ++ B ++ List.replicate β b)
    (hC : C = List.replicate κ b ++ D ++ List.replicate κ b)
    (hn : n' = n + β + κ) :
    wrap A b n C = List.replicate α a ++ wrap B b n' D ++ List.replicate α a := by
  rw [hA, hC, hn]
  simp only [wrap, List.reverse_append, List.reverse_replicate, List.append_assoc,
    merge_replicate_prefix, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- Starting at an interior interface with outer label a, the last parameter
records the literal trim entering that outer band. Every inner run update is
checked along with its raw interface equality. -/
inductive CoreTrim (g : Nat) (C C' : Word) : Nat → List Layer → List Layer → Nat → Prop where
  | center (a κ : Nat)
      (htrim : rawCenter a C g = List.replicate κ (phase a) ++ C' ++ List.replicate κ (phase a)) :
      CoreTrim g C C' a [] [] κ
  | layer (a α β κ : Nat) (l l' : Layer) (ls ls' : List Layer)
      (htrim : rawInterior a l.symbol l.block g =
        List.replicate α (phase a) ++ l'.block ++ List.replicate β (phase l.symbol))
      (hsymbol : l'.symbol = phase l.symbol)
      (hlength : l'.extra + 2 = l.extra + g + β + κ)
      (inner : CoreTrim g C C' l.symbol ls ls' κ) :
      CoreTrim g C C' a (l :: ls) (l' :: ls') α

theorem CoreTrim.identity {g a α : Nat} {C C' : Word} {ls ls' : List Layer}
    (h : CoreTrim g C C' a ls ls' α) :
    rawCore g a ls C = List.replicate α (phase a) ++ source ls' C' ++ List.replicate α (phase a) := by
  induction h with
  | center a κ ht => exact ht
  | layer a α β κ l l' ls ls' ht hs hn hh ih =>
      have he := wrap_redistribute _ l'.block _ (source ls' C')
        (phase a) (phase l.symbol) α β κ (l.extra + g) (l'.extra + 2) ht ih hn
      simpa only [rawCore, source, hs] using he

theorem CoreTrim.layer_count {g a α : Nat} {C C' : Word} {ls ls' : List Layer}
    (h : CoreTrim g C C' a ls ls' α) : ls'.length = ls.length := by
  induction h with
  | center => rfl
  | layer _ _ _ _ _ _ _ _ _ _ _ _ ih => simpa only [List.length_cons] using congrArg Nat.succ ih

theorem CoreTrim.length_identity {g a α : Nat} {C C' : Word} {ls ls' : List Layer}
    (h : CoreTrim g C C' a ls ls' α) (hl : ValidLayers ls) (hC : Bounded C) (hg : g ≤ 1) :
    (source ls' C').length + 2 * α = (source ls C).length + (2 - g) := by
  have he := congrArg List.length h.identity
  rw [← rawCore_identity g a ls C hl hC hg, rawCenter_length a (source ls C) g hg] at he
  simp only [List.length_append, List.length_replicate] at he
  omega

def LegalStep (l : Layer) (ls : List Layer) (C : Word)
    (l' : Layer) (ls' : List Layer) (C' : Word) : Prop :=
  let g := Agent2Exterior.overflow l.symbol l.block
  ∃ j κ, rawExterior l.symbol l.block g = l'.block ++ List.replicate j (phase l.symbol) ∧
    l'.symbol = phase l.symbol ∧ l'.extra + 2 = l.extra + g + j + κ ∧
    CoreTrim g C C' l.symbol ls ls' κ

theorem legal_raw_identity (l : Layer) (ls : List Layer) (C : Word)
    (l' : Layer) (ls' : List Layer) (C' : Word) (h : LegalStep l ls C l' ls' C') :
    rawWord l ls C (Agent2Exterior.overflow l.symbol l.block) = source (l' :: ls') C' := by
  obtain ⟨j,κ,hB,hs,hn,hC⟩ := h
  have he := wrap_redistribute _ l'.block _ (source ls' C') 0 (phase l.symbol) 0 j κ
    (l.extra + Agent2Exterior.overflow l.symbol l.block) (l'.extra + 2)
    (by simpa using hB) hC.identity hn
  simpa only [rawWord, source, hs, List.replicate_zero, List.nil_append, List.append_nil] using he

theorem legal_stepWord (l : Layer) (ls : List Layer) (C : Word)
    (l' : Layer) (ls' : List Layer) (C' : Word)
    (hl : ValidLayers (l :: ls)) (hC : Bounded C) (h : LegalStep l ls C l' ls' C') :
    stepWord (source (l :: ls) C) = source (l' :: ls') C' := by
  rw [stepWord_source l ls C hl hC, legal_raw_identity l ls C l' ls' C' h]

theorem ordinary_legal_step (n : Nat) (l : Layer) (ls : List Layer) (C : Word)
    (l' : Layer) (ls' : List Layer) (C' : Word)
    (hl : ValidLayers (l :: ls)) (hC : Bounded C) (h : LegalStep l ls C l' ls' C')
    (hn : pairWord n = source (l :: ls) C) :
    pairWord (Lychrel196.step n) = source (l' :: ls') C' := by
  rw [ordinary_source_step n l ls C hl hC hn, legal_raw_identity l ls C l' ls' C' h]

theorem literal_exterior_length (a g j : Nat) (B B' : Word)
    (h : rawExterior a B g = B' ++ List.replicate j (phase a)) :
    B'.length + j = B.length + 1 := by
  have he := congrArg List.length h
  rw [rawExterior_length, List.length_append, List.length_replicate] at he
  exact he.symm

theorem literal_interface_length (a b g α β : Nat) (A A' : Word) (hg : g ≤ 1)
    (h : rawInterior a b A g = List.replicate α (phase a) ++ A' ++ List.replicate β (phase b)) :
    A'.length + α + β = A.length + (2 - g) := by
  have he := congrArg List.length h
  rw [rawInterior_length a b A g hg] at he
  simp only [List.length_append, List.length_replicate] at he
  omega

theorem literal_center_length (a g κ : Nat) (C C' : Word) (hg : g ≤ 1)
    (h : rawCenter a C g = List.replicate κ (phase a) ++ C' ++ List.replicate κ (phase a)) :
    C'.length + 2 * κ = C.length + (2 - g) := by
  have he := congrArg List.length h
  rw [rawCenter_length a C g hg] at he
  simp only [List.length_append, List.length_replicate] at he
  omega

end PaperMultiBand

#print axioms PaperMultiBand.CoreTrim.identity
#print axioms PaperMultiBand.CoreTrim.length_identity
#print axioms PaperMultiBand.ordinary_legal_step
#print axioms PaperMultiBand.literal_interface_length
