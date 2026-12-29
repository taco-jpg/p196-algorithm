import HCParityPruneExact
import HCParitySparseRank
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000

/-- Recover the original checked node and terminal bit from the existing
    coverage proof. No coverage of 14,422 old cells is recomputed. -/
theorem hc_cover_old_mask_node (a : Fin 223) (h : Fin 29) (c : Fin 145) (z : Fin 11)
    (hg : HCCoverGate a h c) (he : HCEligible a h c z) (ha : allowed compact (a,z)=true) :
    (∃ i, (hcGraphHNode i).2.1=hcPack a h c ∧ (hcGraphHMask i).testBit z.val=true) ∨
    (∃ i, (hcGraphCNode i).2.1=hcPack a h c ∧ (hcGraphCMask i).testBit z.val=true) := by
  have hb := hc_required_bit a h c z he ha
  rcases hg with h0|⟨hh,hc,hm⟩
  · rw [h0] at hb; simp at hb
  · have ht := congrArg (fun n : Nat => n.testBit z.val) hm
    change (hcRequiredMask a h c &&& hcCoveredMask a h c).testBit z.val=(hcRequiredMask a h c).testBit z.val at ht
    rw [Nat.testBit_and,hb] at ht
    have hcov : (hcCoveredMask a h c).testBit z.val=true := by simpa using ht
    rw [hcCoveredMask,Nat.testBit_or,Bool.or_eq_true] at hcov
    rcases hcov with hx|hx
    · obtain ⟨i,hi,hbit⟩ := (hcMaskUnion_mem hcGraphHMask (hcChoiceH a h c) z.val).1 hx
      exact Or.inl ⟨i,of_decide_eq_true ((List.all_eq_true.mp hh) i hi),hbit⟩
    · obtain ⟨i,hi,hbit⟩ := (hcMaskUnion_mem hcGraphCMask (hcChoiceC a h c) z.val).1 hx
      exact Or.inr ⟨i,of_decide_eq_true ((List.all_eq_true.mp hc) i hi),hbit⟩

theorem original_terminal_pair_delta (s : State) (c : Option Nat) :
    linkPairDelta c (terminalCenter s c)=(terminalExtra s c).toList.length := by
  by_cases h : s.overflow=0 <;> cases c <;> simp [linkPairDelta,terminalCenter,terminalExtra,h]

theorem native_finish_pair_delta (i z : Nat) (hi : i<45) (hz : z<11)
    (row : FinishRow) (hr : row∈finishRows i z) :
    linkPairDelta (slotCenter z) (slotCenter row.slot)=row.extra.toList.length := by
  obtain ⟨_,s,_,_,he,hc⟩ := native_finish_rows_sound i z hi hz row hr
  rw [he,hc]
  exact original_terminal_pair_delta s (slotCenter z)

def rowParity (r : Fin 2) (row : FinishRow) : Fin 2 :=
  parityOf (r.val+row.extra.toList.length)
def cellParity (r : Fin 2) (z w : Fin 11) : Fin 2 :=
  parityOf (r.val+linkPairDelta (slotCenter z.val) (slotCenter w.val))

theorem row_cell_parity (i : Fin 45) (z : Fin 11) (r : Fin 2)
    (row : FinishRow) (hr : row∈finishRows i.val z.val) (hs : row.slot<11) :
    cellParity r z ⟨row.slot,hs⟩=rowParity r row := by
  unfold rowParity cellParity
  rw [native_finish_pair_delta i.val z.val i.isLt z.isLt row hr]

/-- Strict descent with the sparse parity-min rank, at every sufficiently
    long length of the source parity. Only the HEAD target rank changes. -/
def HCParityExit (x : FinalCell HCStates) (r : Fin 2) : Prop :=
  (∃ b, MixedParityLengthExit hcProfile fullProfile x b r ∧
    hcRankHP b (cellParity r x.2 b.2)<hcMinRankP x r) ∨
  (∃ b, MixedParityLengthExit hcProfile center2Profile x b r ∧
    hcRankC b<hcMinRankP x r)

theorem parity_dense_exitH (a : MixedNode HCStates (223*29)) (r : Fin 2)
    (hd : MixedParityDense hcProfile fullProfile a r) (z : Fin 11) (row : FinishRow)
    (hr : row∈finishRows a.1.val z.val) (hs : row.slot<11)
    (hlo : hcRankHP (fullProfile.run a.2.2 row.extra.toList,⟨row.slot,hs⟩) (rowParity r row)
      <hcMinRankP (a.2.1,z) r) :
    HCParityExit (a.2.1,z) r := by
  apply Or.inl
  refine ⟨_,mixed_dense_terminal hcProfile fullProfile a r hd z row hr hs,?_⟩
  rwa [row_cell_parity a.1 z r row hr hs]

theorem parity_dense_exitC (a : MixedNode HCStates (223*145)) (r : Fin 2)
    (hd : MixedParityDense hcProfile center2Profile a r) (z : Fin 11) (row : FinishRow)
    (hr : row∈finishRows a.1.val z.val) (hs : row.slot<11)
    (hlo : hcRankC (center2Profile.run a.2.2 row.extra.toList,⟨row.slot,hs⟩)<hcMinRankP (a.2.1,z) r) :
    HCParityExit (a.2.1,z) r :=
  Or.inr ⟨_,mixed_dense_terminal hcProfile center2Profile a r hd z row hr hs,hlo⟩

/-- The OLD C mask gate is enough: target rank unchanged, source min rank
    only increases. New work is showing the selected node is parity-dense. -/
theorem old_C_mask_dense (i : Fin HCGraphCCount) (z : Fin 11) (r : Fin 2)
    (hb : (hcGraphCMask i).testBit z.val=true)
    (hd : MixedParityDense hcProfile center2Profile (hcGraphCNode i) r) :
    HCParityExit ((hcGraphCNode i).2.1,z) r := by
  rcases (hcGraphC_check i).2.2 with h0|⟨hm,hall⟩
  · rw [h0] at hb; simp at hb
  · have hz := (List.all_eq_true.mp hall) z (List.mem_ofFn.mpr ⟨_,rfl⟩)
    rw [if_pos hb] at hz
    obtain ⟨row,hr,hl⟩ := List.any_eq_true.mp hz
    unfold hcGraphCLowerRow at hl
    split at hl
    next hs =>
      exact parity_dense_exitC (hcGraphCNode i) r hd z row hr hs
        (Nat.lt_of_lt_of_le (of_decide_eq_true hl) (hc_old_min_le_parity _ r))
    next _ => contradiction

/-- Only the sparse target-rank collision condition must be rechecked
    for OLD H assigned bits; the original lower-row gate is reused. -/
def OldHParityCompatible (i : Fin HCGraphHCount) (z : Fin 11) (r : Fin 2) : Prop :=
  ∀ row∈finishRows (hcGraphHNode i).1.val z.val, ∀ hs : row.slot<11,
    hcGraphHLowerRow i z row=true →
    hcRankHP (fullProfile.run (hcGraphHNode i).2.2 row.extra.toList,⟨row.slot,hs⟩) (rowParity r row)
      <hcMinRankP ((hcGraphHNode i).2.1,z) r

theorem old_H_mask_dense (i : Fin HCGraphHCount) (z : Fin 11) (r : Fin 2)
    (hb : (hcGraphHMask i).testBit z.val=true)
    (hd : MixedParityDense hcProfile fullProfile (hcGraphHNode i) r)
    (hcompat : OldHParityCompatible i z r) :
    HCParityExit ((hcGraphHNode i).2.1,z) r := by
  rcases (hcGraphH_check i).2.2 with h0|⟨hm,hall⟩
  · rw [h0] at hb; simp at hb
  · have hz := (List.all_eq_true.mp hall) z (List.mem_ofFn.mpr ⟨_,rfl⟩)
    rw [if_pos hb] at hz
    obtain ⟨row,hr,hl⟩ := List.any_eq_true.mp hz
    have hl' := hl
    unfold hcGraphHLowerRow at hl
    split at hl
    next hs => exact parity_dense_exitH (hcGraphHNode i) r hd z row hr hs (hcompat row hr hs hl')
    next _ => contradiction

/-- Old proof of coverage, with only the local old-bit parity replacement
    obligations supplied by a new phase certificate. No recertification
    of the full 175-module old graph. -/
def HCParityCover : Prop :=
  ∀ (a : Fin 223) (h : Fin 29) (c : Fin 145) (z : Fin 11) (r : Fin 2),
    HCParityEligible a h c z r → allowed compact (a,z)=true → HCParityExit (hcPack a h c,z) r

theorem hc_parity_cover_from_old_masks
    (hH : ∀ (a : Fin 223) (h : Fin 29) (c : Fin 145) (z : Fin 11) (r : Fin 2) (i : Fin HCGraphHCount),
      (hcGraphHNode i).2.1=hcPack a h c → (hcGraphHMask i).testBit z.val=true →
      HCParityEligible a h c z r → HCParityExit (hcPack a h c,z) r)
    (hC : ∀ (a : Fin 223) (h : Fin 29) (c : Fin 145) (z : Fin 11) (r : Fin 2) (i : Fin HCGraphCCount),
      (hcGraphCNode i).2.1=hcPack a h c → (hcGraphCMask i).testBit z.val=true →
      HCParityEligible a h c z r → HCParityExit (hcPack a h c,z) r) : HCParityCover := by
  intro a h c z r he ha
  have hg := hc_cover_cert_member a h c he.1.1
  rcases hc_cover_old_mask_node a h c z hg he.1 ha with ⟨i,hi,hbit⟩|⟨i,hi,hbit⟩
  · exact hH a h c z r i hi hbit he
  · exact hC a h c z r i hi hbit he

#print axioms hc_cover_old_mask_node
#print axioms original_terminal_pair_delta
#print axioms native_finish_pair_delta
#print axioms row_cell_parity
#print axioms parity_dense_exitH
#print axioms parity_dense_exitC
#print axioms old_C_mask_dense
#print axioms old_H_mask_dense
#print axioms hc_parity_cover_from_old_masks
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
