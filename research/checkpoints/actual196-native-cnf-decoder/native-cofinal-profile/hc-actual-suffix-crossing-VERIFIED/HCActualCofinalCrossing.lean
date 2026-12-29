import HCActualSuffixCrossing
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2500
set_option maxHeartbeats 5000000
variable {J : Nat}

/-- The unproved actual cofinal supply condition: a true actual word
    with a preserved literal prefix of arbitrarily large length,
    whose remaining suffix has some exact permutation that leads
    to an original admissible BadWord. No finite observed samples
    constitute this hypothesis. -/
def ActualSuffixCrossSupply : Prop :=
  ∀ B : Nat, ∃ t : Nat, ∃ p xs ys : List Nat, ∃ c : Option Nat,
    B≤p.length ∧ actualWord t=⟨p++xs,c⟩ ∧ List.Perm xs ys ∧
      LiteralBadPath ⟨p++ys,c⟩

abbrev DefectIndex (J : Nat) := Fin J × Fin J × Fin 19 × Fin 19

/-- A full crossing witness retains the genuine actual preserved
    prefix state q and the potentially VIRTUAL intermediate prefix
    state s where the swap happens. These are not identified. -/
def ActualCrossDefectAt (M : DFA J) (i : DefectIndex J) (B : Nat) : Prop :=
  ∃ t : Nat, ∃ p xs ys : List Nat, ∃ c : Option Nat, ∃ l r : List Nat,
    B≤p.length ∧ actualWord t=⟨p++xs,c⟩ ∧ List.Perm xs ys ∧
      LiteralBadPath ⟨p++ys,c⟩ ∧
      List.Perm xs (l++i.2.2.1.val::i.2.2.2.val::r) ∧
      M.run M.start p=i.1 ∧ M.run M.start (p++l)=i.2.1 ∧
      M.final (M.run M.start (p++(l++i.2.2.1.val::i.2.2.2.val::r))) c≠
        M.final (M.run M.start (p++(l++i.2.2.2.val::i.2.2.1.val::r))) c ∧
      M.step (M.step i.2.1 i.2.2.1.val) i.2.2.2.val≠
        M.step (M.step i.2.1 i.2.2.2.val) i.2.2.1.val

theorem actualCrossDefect_mono (M : DFA J) (i : DefectIndex J) (B C : Nat)
    (hBC : B≤C) (h : ActualCrossDefectAt M i C) : ActualCrossDefectAt M i B := by
  obtain ⟨t,p,xs,ys,c,l,r,hC,hrest⟩ := h
  exact ⟨t,p,xs,ys,c,l,r,Nat.le_trans hBC hC,hrest⟩

/-- Finite-index lifting of a physical crossing at one arbitrary
    actual prefix width. The witness retains both states and both
    letters in the original valid alphabet. -/
theorem actual_crossing_index_exists (M : DFA J) (hc : Closed M)
    (hsafe : Safe M) (hs : M.accepts ⟨[7],some 18⟩)
    (hsupply : ActualSuffixCrossSupply) (B : Nat) :
    ∃ i : DefectIndex J, ActualCrossDefectAt M i B := by
  obtain ⟨t,p,xs,ys,c,hB,ha,hp,hbad⟩ := hsupply B
  obtain ⟨l,r,a,b,hperm,ha19,hb19,hchange,hdefect⟩ :=
    actual_suffix_crossing M hc hsafe hs t p xs ys c ha hp hbad
  exact ⟨(M.run M.start p,M.run M.start (p++l),⟨a,ha19⟩,⟨b,hb19⟩),
    t,p,xs,ys,c,l,r,hB,ha,hp,hbad,hperm,rfl,rfl,hchange,hdefect⟩

def defectIndices (J : Nat) : List (DefectIndex J) :=
  (List.finRange J).flatMap (fun q =>
    (List.finRange J).flatMap (fun s =>
      (List.finRange 19).flatMap (fun a =>
        (List.finRange 19).map (fun b => (q,s,a,b)))))

theorem defectIndices_all (i : DefectIndex J) : i∈defectIndices J := by
  rcases i with ⟨q,s,a,b⟩
  exact List.mem_flatMap.mpr ⟨q,List.mem_ofFn.mpr ⟨_,rfl⟩,
    List.mem_flatMap.mpr ⟨s,List.mem_ofFn.mpr ⟨_,rfl⟩,
      List.mem_flatMap.mpr ⟨a,List.mem_ofFn.mpr ⟨_,rfl⟩,
        List.mem_map.mpr ⟨b,List.mem_ofFn.mpr ⟨_,rfl⟩,rfl⟩⟩⟩⟩

/-- Conditional unbounded actual suffix crossing yields a FIXED
    pair of original M states and FIXED pair of coefficients that
    exhibit local noncommutation beyond every preserved actual
    prefix bound. Finite compactness cannot imply infinitely many
    distinct defects; another separating invariant would be needed. -/
theorem original_cofinal_crossing_fixed_defect (M : DFA J)
    (hc : Closed M) (hsafe : Safe M) (hs : M.accepts ⟨[7],some 18⟩)
    (hsupply : ActualSuffixCrossSupply) :
    ∃ i : DefectIndex J, ∀ B, ActualCrossDefectAt M i B := by
  have H : ∀ B, ∃ i∈defectIndices J, ActualCrossDefectAt M i B := by
    intro B
    obtain ⟨i,hi⟩ := actual_crossing_index_exists M hc hsafe hs hsupply B
    exact ⟨i,defectIndices_all i,hi⟩
  obtain ⟨i,_,hi⟩ := finite_cofinal_fiber _ (ActualCrossDefectAt M)
    (actualCrossDefect_mono M) H
  exact ⟨i,hi⟩

/-- If local commutation is guaranteed beyond one cutoff for every
    continuation of a genuine actual prefix (including reordered
    virtual continuations), the cofinal supply would be impossible.
    It does not suffice to assert commuting only on actual literal
    paths, because the swap can occur in a virtual intermediate. -/
theorem no_original_eventual_prefix_commutation_if_cofinal_crossing (M : DFA J)
    (hsupply : ActualSuffixCrossSupply) (B : Nat)
    (hcomm : ∀ t p xs c, B≤p.length → actualWord t=⟨p++xs,c⟩ →
      ∀ l (a b : Fin 19),
      M.step (M.step (M.run M.start (p++l)) a.val) b.val=
        M.step (M.step (M.run M.start (p++l)) b.val) a.val) :
    Closed M → Safe M → ¬ M.accepts ⟨[7],some 18⟩ := by
  intro hc hsafe hs
  obtain ⟨i,hi⟩ := original_cofinal_crossing_fixed_defect M hc hsafe hs hsupply
  obtain ⟨t,p,xs,ys,c,l,r,hB,ha,hp,hbad,hperm,hq,hs',hchange,hdefect⟩ := hi B
  have hh := hcomm t p xs c hB ha l i.2.2.1 i.2.2.2
  rw [hs'] at hh
  exact hdefect hh

#print axioms ActualSuffixCrossSupply
#print axioms ActualCrossDefectAt
#print axioms actualCrossDefect_mono
#print axioms actual_crossing_index_exists
#print axioms defectIndices
#print axioms defectIndices_all
#print axioms original_cofinal_crossing_fixed_defect
#print axioms no_original_eventual_prefix_commutation_if_cofinal_crossing
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
