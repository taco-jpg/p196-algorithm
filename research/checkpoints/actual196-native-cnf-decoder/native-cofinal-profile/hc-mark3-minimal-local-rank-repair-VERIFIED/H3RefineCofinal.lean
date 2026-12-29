import H3RefineFamilies
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2000
set_option maxHeartbeats 5000000

/-- Full original physical cofinal edge, retaining both actual complete
    HC states and BOTH transition-group states. Target parity is forced
    by the original literal-center pair and not chosen independently. -/
def H3RFullEdge (x y : FinalCell HCStates) (r g g' : Fin 2) : Prop :=
  ∀ B, ∃ u v : Word, Link u v ∧ B≤u.pairs.length ∧ B≤v.pairs.length ∧
    hcProfile.run hcProfile.start u.pairs=x.1 ∧ u.center=slotCenter x.2.val ∧
    hcProfile.run hcProfile.start v.pairs=y.1 ∧ v.center=slotCenter y.2.val ∧
    u.pairs.length%2=r.val ∧ v.pairs.length%2=(cellParity r x.2 y.2).val ∧
    h3Group.run h3Group.start u.pairs=g ∧ h3Group.run h3Group.start v.pairs=g'

theorem h3r_group_zero (xs : List Nat) (h : 3∉xs) :
    h3Group.run h3Group.start xs=0 := h3_group_unmarked xs h3Group.start h

theorem h3r_repeatPair_no3 (q o n : Nat) (hq : q≠3) (ho : o≠3) :
    3∉repeatPair q o n := by
  induction n with
  | zero => simp [repeatPair]
  | succ n ih => simp [repeatPair,ih,hq,ho,Ne.symm hq,Ne.symm ho]

theorem h3r_family_cofinal (U V : Nat → Word) (x y : FinalCell HCStates) (r g g' : Fin 2)
    (hf : H3RFamily U V x y)
    (hs : ∀ n, h3Group.run h3Group.start (U n).pairs=g)
    (ht : ∀ n, h3Group.run h3Group.start (V n).pairs=g')
    (hsupply : ∀ B, ∃ n, B≤(U n).pairs.length ∧ (U n).pairs.length%2=r.val) :
    H3RFullEdge x y r g g' := by
  intro B
  obtain ⟨n,hu,hur⟩ := hsupply B
  obtain ⟨hl,hq,huc,hv,hvc⟩ := hf n
  have hpar := link_mod_delta hl 2 r.val hur
  rw [huc,hvc] at hpar
  exact ⟨U n,V n,hl,hu,Nat.le_trans hu (link_pairs_mono hl),hq,huc,hv,hvc,hur,hpar,hs n,ht n⟩

theorem h3r_unit_cofinal (U V : Nat → Word) (x y : FinalCell HCStates) (r g g' : Fin 2) (a : Nat)
    (hf : H3RFamily U V x y)
    (hs : ∀ n, h3Group.run h3Group.start (U n).pairs=g)
    (ht : ∀ n, h3Group.run h3Group.start (V n).pairs=g')
    (hlen : ∀ n, (U n).pairs.length=a+n) : H3RFullEdge x y r g g' := by
  apply h3r_family_cofinal U V x y r g g' hf hs ht
  intro B
  obtain ⟨n,hn,hmod⟩ := parikh_shift_residue 2 a r.val B (by decide) r.isLt
  exact ⟨n,by rw [hlen]; omega,by rwa [hlen]⟩

theorem h3r_group_uE1 (n : Nat) : h3Group.run h3Group.start (h3rUE1 n).pairs=1 := by
  change h3Group.run h3Group.start (([1,0]++List.replicate n 0)++[3])=1
  have h0 : 3∉([1,0]++List.replicate n 0 : List Nat) := by simp
  rw [DFA.run_append,h3_group_unmarked _ _ h0]
  decide
theorem h3r_group_vE1 (n : Nat) : h3Group.run h3Group.start (h3rVE1 n).pairs=0 := by
  apply h3r_group_zero
  simp [h3rVE1,h3rOutE1,h3rRowE1]
theorem h3r_lenE1 (n : Nat) : (h3rUE1 n).pairs.length=3+n := by
  simp [h3rUE1,h3rInE1] <;> omega
theorem h3r_edgeE1 (r : Fin 2) : H3RFullEdge h3rCell0 h3rCell1 r 1 0 :=
  h3r_unit_cofinal _ _ _ _ r _ _ 3 h3r_familyE1 h3r_group_uE1 h3r_group_vE1 h3r_lenE1
theorem h3r_group_uE2 (n : Nat) : h3Group.run h3Group.start (h3rUE2 n).pairs=0 := by
  apply h3r_group_zero
  simp [h3rUE2,h3rInE2]
theorem h3r_group_vE2 (n : Nat) : h3Group.run h3Group.start (h3rVE2 n).pairs=0 := by
  apply h3r_group_zero
  simp [h3rVE2,h3rOutE2,h3rRowE2]
theorem h3r_lenE2 (n : Nat) : (h3rUE2 n).pairs.length=5+n := by
  simp [h3rUE2,h3rInE2] <;> omega
theorem h3r_edgeE2 (r : Fin 2) : H3RFullEdge h3rCell1 h3rCell2 r 0 0 :=
  h3r_unit_cofinal _ _ _ _ r _ _ 5 h3r_familyE2 h3r_group_uE2 h3r_group_vE2 h3r_lenE2
theorem h3r_group_uE3 (n : Nat) : h3Group.run h3Group.start (h3rUE3 n).pairs=0 := by
  apply h3r_group_zero
  simp [h3rUE3,h3rInE3]
theorem h3r_group_vE3 (n : Nat) : h3Group.run h3Group.start (h3rVE3 n).pairs=0 := by
  apply h3r_group_zero
  simp [h3rVE3,h3rOutE3,h3rRowE3]
theorem h3r_lenE3 (n : Nat) : (h3rUE3 n).pairs.length=4+n := by
  simp [h3rUE3,h3rInE3] <;> omega
theorem h3r_edgeE3 (r : Fin 2) : H3RFullEdge h3rCell2 h3rCell3 r 0 0 :=
  h3r_unit_cofinal _ _ _ _ r _ _ 4 h3r_familyE3 h3r_group_uE3 h3r_group_vE3 h3r_lenE3
theorem h3r_group_uE4 (n : Nat) : h3Group.run h3Group.start (h3rUE4 n).pairs=0 := by
  apply h3r_group_zero
  simp [h3rUE4,h3rInE4]
theorem h3r_group_vE4 (n : Nat) : h3Group.run h3Group.start (h3rVE4 n).pairs=0 := by
  apply h3r_group_zero
  simp [h3rVE4,h3rOutE4,h3rRowE4]
theorem h3r_lenE4 (n : Nat) : (h3rUE4 n).pairs.length=2+n := by
  simp [h3rUE4,h3rInE4] <;> omega
theorem h3r_edgeE4 (r : Fin 2) : H3RFullEdge h3rCell3 h3rCell4 r 0 0 :=
  h3r_unit_cofinal _ _ _ _ r _ _ 2 h3r_familyE4 h3r_group_uE4 h3r_group_vE4 h3r_lenE4
theorem h3r_group_uE5Odd (n : Nat) : h3Group.run h3Group.start (h3rUE5Odd n).pairs=0 := by
  apply h3r_group_zero
  simp [h3rUE5Odd,h3rInE5Odd,h3r_repeatPair_no3 0 18 n (by decide) (by decide)]
theorem h3r_group_vE5Odd (n : Nat) : h3Group.run h3Group.start (h3rVE5Odd n).pairs=0 := by
  apply h3r_group_zero
  simp [h3rVE5Odd,h3rOutE5Odd,h3rRowE5Odd,h3r_repeatPair_no3 9 9 n (by decide) (by decide)]
theorem h3r_lenE5Odd (n : Nat) : (h3rUE5Odd n).pairs.length=3+2*n := by
  simp [h3rUE5Odd,h3rInE5Odd,repeat_pair_length] <;> omega
theorem h3r_group_uE5Even (n : Nat) : h3Group.run h3Group.start (h3rUE5Even n).pairs=0 := by
  apply h3r_group_zero
  simp [h3rUE5Even,h3rInE5Even,h3r_repeatPair_no3 0 18 n (by decide) (by decide)]
theorem h3r_group_vE5Even (n : Nat) : h3Group.run h3Group.start (h3rVE5Even n).pairs=0 := by
  apply h3r_group_zero
  simp [h3rVE5Even,h3rOutE5Even,h3rRowE5Even,h3r_repeatPair_no3 9 9 n (by decide) (by decide)]
theorem h3r_lenE5Even (n : Nat) : (h3rUE5Even n).pairs.length=6+2*n := by
  simp [h3rUE5Even,h3rInE5Even,repeat_pair_length] <;> omega

theorem h3r_edgeE5 (r : Fin 2) : H3RFullEdge h3rCell4 h3rCell5 r 0 0 := by
  have hr : r=0 ∨ r=1 := by have := r.isLt; omega
  rcases hr with rfl|rfl
  · apply h3r_family_cofinal _ _ _ _ _ _ _ h3r_familyE5Even h3r_group_uE5Even h3r_group_vE5Even
    intro B
    refine ⟨B,?_,?_⟩ <;> rw [h3r_lenE5Even] <;> omega
  · apply h3r_family_cofinal _ _ _ _ _ _ _ h3r_familyE5Odd h3r_group_uE5Odd h3r_group_vE5Odd
    intro B
    refine ⟨B,?_,?_⟩ <;> rw [h3r_lenE5Odd] <;> omega

#print axioms h3r_group_zero
#print axioms h3r_repeatPair_no3
#print axioms h3r_family_cofinal
#print axioms h3r_unit_cofinal
#print axioms h3r_group_uE1
#print axioms h3r_group_vE1
#print axioms h3r_lenE1
#print axioms h3r_edgeE1
#print axioms h3r_group_uE2
#print axioms h3r_group_vE2
#print axioms h3r_lenE2
#print axioms h3r_edgeE2
#print axioms h3r_group_uE3
#print axioms h3r_group_vE3
#print axioms h3r_lenE3
#print axioms h3r_edgeE3
#print axioms h3r_group_uE4
#print axioms h3r_group_vE4
#print axioms h3r_lenE4
#print axioms h3r_edgeE4
#print axioms h3r_group_uE5Odd
#print axioms h3r_group_vE5Odd
#print axioms h3r_lenE5Odd
#print axioms h3r_group_uE5Even
#print axioms h3r_group_vE5Even
#print axioms h3r_lenE5Even
#print axioms h3r_edgeE5
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
