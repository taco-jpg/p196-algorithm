import HCCofinalResult
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5000000
variable {K J : Nat}

/-- Only genuine physically reconstructible source words, with a next
    original Link; not arbitrary strings satisfying a terminal label. -/
def PhysicalAt (R : DFA K) (x : FinalCell K) (B : Nat) (u : Word) : Prop :=
  B≤u.pairs.length ∧ R.run R.start u.pairs=x.1 ∧
  u.center=slotCenter x.2.val ∧ ∃ w, Link u w

def PhysLongAccepted (R : DFA K) (M : DFA J) (x : FinalCell K) (B : Nat) : Prop :=
  ∃ u, PhysicalAt R x B u ∧ M.accepts u

def CofinalPhysAccepted (R : DFA K) (M : DFA J) (x : FinalCell K) : Prop :=
  ∀ B, PhysLongAccepted R M x B

theorem cofinal_actual_phys_accepted (R : DFA K) (M : DFA J)
    (hc : Closed M) (hs : M.accepts ⟨[7],some 18⟩) (a : FinalCell K)
    (ha : CofinalActual R a) : CofinalPhysAccepted R M a := by
  intro B
  obtain ⟨t,ht,hq,hc'⟩ := ha B
  exact ⟨actualWord t,⟨ht,hq,hc',actualWord (t+1),actual_link t⟩,
    actual_accepts_every M hc hs t⟩

theorem cofinal_phys_accepted_physical (R : DFA K) (M : DFA J)
    (x : FinalCell K) (h : CofinalPhysAccepted R M x) : CofinalPhysical R x := by
  intro B
  obtain ⟨u,⟨hu,hq,hc,v,hl⟩,_⟩ := h B
  exact ⟨u,v,hl,hu,hq,hc⟩

/-- Walk the finite projected bad path, maintaining cofinally accepted
    physical cells until a selected physical edge first exits that class.
    The boundary cell need not itself be cofinally actual. -/
theorem cofinal_bad_has_break (R : DFA K) (M : DFA J)
    (hsub : Includes M R) {a : FinalCell K} (hb : CofinalBad R a)
    (ha : CofinalPhysAccepted R M a) :
    ∃ x y : FinalCell K, CofinalPhysAccepted R M x ∧
      CofinalLink R x y ∧ ¬ CofinalPhysAccepted R M y ∧ CofinalBad R y := by
  induction hb with
  | denied hd =>
    obtain ⟨u,⟨hu,hq,hc,_⟩,ha⟩ := ha 0
    exact False.elim (Bool.false_ne_true (hd.symm.trans
      (long_allowed R M 0 _ hsub ⟨u,hu,hq,hc,ha⟩)))
  | @prior x y he hy ih =>
    by_cases ht : CofinalPhysAccepted R M y
    · exact ih ht
    · exact ⟨x,y,ha,he,ht,hy⟩

/-- A single fixed source and target profile suffice. The negative source
    is forced to be rejected because its exact physical image lies beyond
    the target's finite accepted-physical cutoff. -/
def PhysicalOpposite (R : DFA K) (M : DFA J) (x y : FinalCell K)
    (B : Nat) (i j : Fin J) : Prop :=
  ∃ u v w : Word,
    PhysicalAt R x B u ∧ M.accepts u ∧
    Link v w ∧ B≤v.pairs.length ∧ B≤w.pairs.length ∧
    R.run R.start v.pairs=x.1 ∧ v.center=slotCenter x.2.val ∧
    R.run R.start w.pairs=y.1 ∧ w.center=slotCenter y.2.val ∧
    ¬ M.accepts v ∧ ¬ M.accepts w ∧
    M.run M.start u.pairs=i ∧ M.run M.start v.pairs=j

theorem physical_opposite_mono (R : DFA K) (M : DFA J) (x y : FinalCell K)
    (i j : Fin J) (B D : Nat) (hBD : B≤D)
    (h : PhysicalOpposite R M x y D i j) : PhysicalOpposite R M x y B i j := by
  obtain ⟨u,v,w,⟨hu,hq,hc,hl⟩,ha,hvw,hv,hw,hq',hc',hwq,hwc,hn,hnw,hi,hj⟩ := h
  exact ⟨u,v,w,⟨Nat.le_trans hBD hu,hq,hc,hl⟩,ha,hvw,Nat.le_trans hBD hv,Nat.le_trans hBD hw,
    hq',hc',hwq,hwc,hn,hnw,hi,hj⟩

theorem physical_opposite_exists (R : DFA K) (M : DFA J)
    (hc : Closed M) (hs : M.accepts ⟨[7],some 18⟩)
    (x y : FinalCell K) (ha : CofinalPhysAccepted R M x)
    (he : CofinalLink R x y) (hn : ¬ CofinalPhysAccepted R M y) (B : Nat) :
    ∃ i j : Fin J, PhysicalOpposite R M x y B i j := by
  classical
  obtain ⟨D,hD⟩ := Classical.not_forall.mp hn
  obtain ⟨u,hu,huacc⟩ := ha B
  obtain ⟨v,w,hvw,hv,hw,hrv,hcv,hrw,hcw⟩ := he (max B D)
  have hnw : ¬ M.accepts w := by
    intro hwacc
    obtain ⟨z,hz⟩ := next_link_exists hvw
    exact hD ⟨w,⟨Nat.le_trans (Nat.le_max_right B D) hw,hrw,hcw,z,hz⟩,hwacc⟩
  have hnv : ¬ M.accepts v := by
    intro hvacc
    exact hnw (((image_inclusion M).2 ⟨hc,hs⟩) _
      ((exact_image M _).2 (Or.inr ⟨v,hvacc,hvw⟩)))
  exact ⟨M.run M.start u.pairs,M.run M.start v.pairs,u,v,w,hu,huacc,hvw,
    Nat.le_trans (Nat.le_max_left B D) hv,Nat.le_trans (Nat.le_max_left B D) hw,
    hrv,hcv,hrw,hcw,hnv,hnw,rfl,rfl⟩

theorem opposite_colors_ne (R : DFA K) (M : DFA J) (x y : FinalCell K)
    (i j : Fin J) (B : Nat) (h : PhysicalOpposite R M x y B i j) : i≠j := by
  intro hij
  obtain ⟨u,v,w,⟨_,_,hcu,_⟩,ha,_,_,_,_,hcv,_,_,hn,_,hi,hj⟩ := h
  apply hn
  unfold DFA.accepts at ha ⊢
  rw [hi,hcu] at ha
  rw [hj,hcv,←hij]
  exact ha

/-- Finite-state pigeonhole fixes BOTH hidden prefix states uniformly in
    every cutoff. It does not produce increasingly many hidden states. -/
theorem cofinal_break_fixed_colors (R : DFA K) (M : DFA J)
    (hc : Closed M) (hs : M.accepts ⟨[7],some 18⟩)
    (x y : FinalCell K) (ha : CofinalPhysAccepted R M x)
    (he : CofinalLink R x y) (hn : ¬ CofinalPhysAccepted R M y) :
    ∃ i j : Fin J, i≠j ∧ ∀ B, PhysicalOpposite R M x y B i j := by
  let P (i j : Fin J) (B : Nat) := PhysicalOpposite R M x y B i j
  have hm : ∀ i j l m, l≤m → P i j m → P i j l :=
    physical_opposite_mono R M x y
  have H : ∀ B, ∃ i∈List.finRange J, ∃ j∈List.finRange J, P i j B := by
    intro B
    obtain ⟨i,j,h⟩ := physical_opposite_exists R M hc hs x y ha he hn B
    exact ⟨i,List.mem_ofFn.mpr ⟨_,rfl⟩,j,List.mem_ofFn.mpr ⟨_,rfl⟩,h⟩
  obtain ⟨i,_,hi⟩ := finite_cofinal_fiber (List.finRange J)
    (fun i B => ∃ j∈List.finRange J, P i j B)
    (fun i l m hle hp => by obtain ⟨j,hj,hp⟩ := hp; exact ⟨j,hj,hm i j l m hle hp⟩) H
  obtain ⟨j,_,hj⟩ := finite_cofinal_fiber (List.finRange J) (P i) (hm i) hi
  exact ⟨i,j,opposite_colors_ne R M x y i j 0 (hj 0),hj⟩

/-- The original Closed/Safe/seed assumptions force two persistent hidden
    residual colors in ONE exact, physically eligible combined profile cell.
    The target is physically cofinal and bad but never cofinally accepted.
    This is necessary for an arbitrary candidate, not a contradiction. -/
theorem original_combined_hidden_colors (M : DFA J)
    (hc : Closed M) (hsafe : Safe M) (hs : M.accepts ⟨[7],some 18⟩) :
    ∃ (a : Fin 223) (h : Fin 29) (c : Fin 145) (z : Fin 11)
      (y : FinalCell HCStates) (i j : Fin J),
      HCEligible a h c z ∧ i≠j ∧
      CofinalLink hcProfile (hcPack a h c,z) y ∧
      ¬ CofinalPhysAccepted hcProfile M y ∧ CofinalBad hcProfile y ∧
      ∀ B, PhysicalOpposite hcProfile M (hcPack a h c,z) y B i j := by
  have hi := (image_inclusion M).2 ⟨hc,hs⟩
  have hsafe' : Safe (image M) := fun L p ha hw => hsafe L p ha (hi _ hw)
  have hsub : Includes M hcProfile := fun w hw => (join_accepts fullProfile c2Min w).2
    ((join_accepts compact fullHead29 w).2 ((compact_language w).2 ((learner_maximal M).1 hsafe' w hw)))
  obtain ⟨x0,hact,hbad⟩ := hc_actual_bad
  have haccepted := cofinal_actual_phys_accepted hcProfile M hc hs x0 hact
  obtain ⟨x,y,hx,he,hn,hy⟩ := cofinal_bad_has_break hcProfile M hsub hbad haccepted
  obtain ⟨a,h,c,z,rfl⟩ := hc_cell_decomp x
  have hel := hc_physical_eligible a h c z (cofinal_phys_accepted_physical hcProfile M _ hx)
  obtain ⟨i,j,hij,hcof⟩ := cofinal_break_fixed_colors hcProfile M hc hs _ y hx he hn
  exact ⟨a,h,c,z,y,i,j,hel,hij,he,hn,hy,hcof⟩

/-- Explicit semantic witnesses at every cutoff, with original positive
    physical reconstruction and a rejected source-to-rejected-image link.
    The two original words share all specified observation residuals. -/
theorem original_combined_semantic_split (M : DFA J)
    (hc : Closed M) (hsafe : Safe M) (hs : M.accepts ⟨[7],some 18⟩) :
    ∃ i j : Fin J, i≠j ∧ ∀ B,
      ∃ u v w : Word,
      (∃ u', Link u u') ∧ Link v w ∧
      B≤u.pairs.length ∧ B≤v.pairs.length ∧ B≤w.pairs.length ∧
      compact.run compact.start u.pairs=compact.run compact.start v.pairs ∧
      HeadResidual obs1 u.pairs v.pairs ∧ HeadResidual centerObs2 u.pairs v.pairs ∧
      OutputTerminalResidual u.pairs v.pairs ∧ u.center=v.center ∧
      M.accepts u ∧ ¬ M.accepts v ∧ ¬ M.accepts w ∧
      M.run M.start u.pairs=i ∧ M.run M.start v.pairs=j := by
  obtain ⟨a,h,c,z,y,i,j,_,hij,_,_,_,hall⟩ := original_combined_hidden_colors M hc hsafe hs
  refine ⟨i,j,hij,?_⟩
  intro B
  obtain ⟨u,v,w,⟨hu,hru,hcu,hlu⟩,hua,hlv,hv,hw,hrv,hcv,_,_,hva,hwa,hi,hj⟩ := hall B
  have heq := hru.trans hrv.symm
  rw [hc_run_pack,hc_run_pack] at heq
  obtain ⟨ha,hh,hz⟩ := hc_pack_injective heq
  exact ⟨u,v,w,hlu,hlv,hu,hv,hw,ha,full_head1_residual hh,c2_residual hz,
    output_terminal_compact_factor ha,hcu.trans hcv.symm,hua,hva,hwa,hi,hj⟩

#print axioms cofinal_actual_phys_accepted
#print axioms cofinal_phys_accepted_physical
#print axioms cofinal_bad_has_break
#print axioms physical_opposite_mono
#print axioms physical_opposite_exists
#print axioms opposite_colors_ne
#print axioms cofinal_break_fixed_colors
#print axioms original_combined_hidden_colors
#print axioms original_combined_semantic_split
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
