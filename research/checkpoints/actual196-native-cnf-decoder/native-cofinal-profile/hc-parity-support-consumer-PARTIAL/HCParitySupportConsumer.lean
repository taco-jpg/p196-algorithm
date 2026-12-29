import HCParitySupportHData
import HCParitySupportCData
import HCParityOverrideCompat
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000

def HCParityPruned (a : Fin HCStates) (r : Fin 2) : Prop :=
  (hcProjO a,r)∈compactParityForbidden ∨
  (hcProjO a,(unpack c2Min.positive a).2,r)∈centerParityExtraForbidden
instance (a : Fin HCStates) (r : Fin 2) : Decidable (HCParityPruned a r) := by
  unfold HCParityPruned; infer_instance
theorem hc_eligible_not_pruned (a : Fin 223) (h : Fin 29) (c : Fin 145)
    (z : Fin 11) (r : Fin 2) (he : HCParityEligible a h c z r) :
    ¬ HCParityPruned (hcPack a h c) r := by
  unfold HCParityPruned
  rw [hc_projO_pack]
  unfold hcPack
  rw [unpack_pack]
  exact fun hbad => hbad.elim he.2.1 he.2.2

def replacementMask (rs : List (Fin 153)) : Nat :=
  hcSlotMaskOf (rs.map fun j => (hcParityReplacement j).slot)

def ReplacementSourceGate (a : Fin HCStates) (r : Fin 2) (rs : List (Fin 153)) : Prop :=
  ∀ j∈rs, (hcParityReplacement j).src=a ∧ (hcParityReplacement j).parity=r
instance (a : Fin HCStates) (r : Fin 2) (rs : List (Fin 153)) :
    Decidable (ReplacementSourceGate a r rs) := by unfold ReplacementSourceGate; infer_instance

def HCParityReplacementGate (j : Fin 153) : Prop :=
  let t := hcParityReplacement j
  match t.ref with
  | .h k =>
    let p := hcPhaseHDensePoint k
    let n := hcPhaseHNode p.1
    n.2.1=t.src ∧ p.2=t.parity ∧ t.terminal∈finishRows n.1.val t.slot.val ∧
    if hs : t.terminal.slot<11 then
      hcRankHP (fullProfile.run n.2.2 t.terminal.extra.toList,⟨t.terminal.slot,hs⟩)
        (rowParity t.parity t.terminal)<hcMinRankP (t.src,t.slot) t.parity
    else False
  | .c k =>
    let p := hcPhaseCDensePoint k
    let n := hcPhaseCNode p.1
    n.2.1=t.src ∧ p.2=t.parity ∧ t.terminal∈finishRows n.1.val t.slot.val ∧
    if hs : t.terminal.slot<11 then
      hcRankC (center2Profile.run n.2.2 t.terminal.extra.toList,⟨t.terminal.slot,hs⟩)
        <hcMinRankP (t.src,t.slot) t.parity
    else False
instance (j : Fin 153) : Decidable (HCParityReplacementGate j) := by
  unfold HCParityReplacementGate
  dsimp only
  split <;> infer_instance

theorem replacement_gate_sound (j : Fin 153)
    (hH : ∀ k, MixedParityDense hcProfile fullProfile
      (hcPhaseHNode (hcPhaseHDensePoint k).1) (hcPhaseHDensePoint k).2)
    (hC : ∀ k, MixedParityDense hcProfile center2Profile
      (hcPhaseCNode (hcPhaseCDensePoint k).1) (hcPhaseCDensePoint k).2)
    (hg : HCParityReplacementGate j) :
    HCParityExit ((hcParityReplacement j).src,(hcParityReplacement j).slot) (hcParityReplacement j).parity := by
  unfold HCParityReplacementGate at hg
  dsimp only at hg
  split at hg
  next k hk =>
    rcases hg with ⟨ha,hp,hr,hl⟩
    split at hl
    next hs =>
      have hd := hH k
      rw [hp] at hd
      rw [← ha] at hl ⊢
      exact parity_dense_exitH _ _ hd _ _ hr hs hl
    next hs => contradiction
  next k hk =>
    rcases hg with ⟨ha,hp,hr,hl⟩
    split at hl
    next hs =>
      have hd := hC k
      rw [hp] at hd
      rw [← ha] at hl ⊢
      exact parity_dense_exitC _ _ hd _ _ hr hs hl
    next hs => contradiction

theorem replacement_mask_sound (a : Fin HCStates) (z : Fin 11) (r : Fin 2) (rs : List (Fin 153))
    (hgate : ReplacementSourceGate a r rs)
    (hrep : ∀ j, HCParityExit ((hcParityReplacement j).src,(hcParityReplacement j).slot) (hcParityReplacement j).parity)
    (hb : (replacementMask rs).testBit z.val=true) : HCParityExit (a,z) r := by
  unfold replacementMask at hb
  obtain ⟨j,hj,hz⟩ := List.mem_map.mp ((hcSlotMaskOf_mem _ _).1 hb)
  have h := hgate j hj
  simpa only [h.1,h.2,hz] using hrep j

/-- Old-bit coverage decomposes into one dense old node and a list of
    explicit replacement witnesses. Pruned parities require neither. -/
def HCParitySupportHGate (i : Fin HCGraphHCount) (r : Fin 2) : Prop :=
  let b := hcGraphHNode i
  let s := hcParitySupportHData i r
  hcGraphHMask i=0 ∨ HCParityPruned b.2.1 r ∨
    ((hcGraphHMask i &&& (s.1 ||| replacementMask s.2.2))=hcGraphHMask i ∧
      (s.1=0 ∨ hcPhaseHDensePoint s.2.1=(phaseOldLift i,r)) ∧
      ReplacementSourceGate b.2.1 r s.2.2)
instance (i : Fin HCGraphHCount) (r : Fin 2) : Decidable (HCParitySupportHGate i r) := by
  unfold HCParitySupportHGate; infer_instance

def HCParitySupportCGate (i : Fin HCGraphCCount) (r : Fin 2) : Prop :=
  let b := hcGraphCNode i
  let s := hcParitySupportCData i r
  hcGraphCMask i=0 ∨ HCParityPruned b.2.1 r ∨
    ((hcGraphCMask i &&& (s.1 ||| replacementMask s.2.2))=hcGraphCMask i ∧
      (s.1=0 ∨ hcPhaseCDensePoint s.2.1=(phaseOldLift i,r)) ∧
      ReplacementSourceGate b.2.1 r s.2.2)
instance (i : Fin HCGraphCCount) (r : Fin 2) : Decidable (HCParitySupportCGate i r) := by
  unfold HCParitySupportCGate; infer_instance

theorem support_bit_or (m u v : Nat) (z : Fin 11)
    (h : (m &&& (u ||| v))=m) (hb : m.testBit z.val=true) :
    u.testBit z.val=true ∨ v.testBit z.val=true := by
  have ht := congrArg (fun n : Nat => n.testBit z.val) h
  change (m &&& (u ||| v)).testBit z.val=m.testBit z.val at ht
  rw [Nat.testBit_and,Nat.testBit_or,hb] at ht
  simpa using ht

theorem hc_H_support_sound (i : Fin HCGraphHCount) (z : Fin 11) (r : Fin 2)
    (hd : ∀ k, MixedParityDense hcProfile fullProfile
      (hcPhaseHNode (hcPhaseHDensePoint k).1) (hcPhaseHDensePoint k).2)
    (hrep : ∀ j, HCParityExit ((hcParityReplacement j).src,(hcParityReplacement j).slot) (hcParityReplacement j).parity)
    (hg : HCParitySupportHGate i r)
    (hb : (hcGraphHMask i).testBit z.val=true)
    (hp : ¬ HCParityPruned (hcGraphHNode i).2.1 r)
    (hc : (hcParitySupportHData i r).1.testBit z.val=true → OldHParityCompatible i z r) :
    HCParityExit ((hcGraphHNode i).2.1,z) r := by
  rcases hg with h0|hpr|⟨hm,hs,hr⟩
  · rw [h0] at hb; simp at hb
  · exact False.elim (hp hpr)
  rcases support_bit_or _ _ _ z hm hb with hbit|hbit
  · rcases hs with h0|hpt
    · rw [h0] at hbit; simp at hbit
    · have hden := hd (hcParitySupportHData i r).2.1
      rw [hpt] at hden
      change MixedParityDense hcProfile fullProfile
        (phaseNodeExtend hcGraphHCert hcPhaseHNewNode (phaseOldLift i)) r at hden
      rw [phase_node_old] at hden
      exact old_H_mask_dense i z r hb hden (hc hbit)
  · exact replacement_mask_sound _ z r _ hr hrep hbit

theorem hc_C_support_sound (i : Fin HCGraphCCount) (z : Fin 11) (r : Fin 2)
    (hd : ∀ k, MixedParityDense hcProfile center2Profile
      (hcPhaseCNode (hcPhaseCDensePoint k).1) (hcPhaseCDensePoint k).2)
    (hrep : ∀ j, HCParityExit ((hcParityReplacement j).src,(hcParityReplacement j).slot) (hcParityReplacement j).parity)
    (hg : HCParitySupportCGate i r)
    (hb : (hcGraphCMask i).testBit z.val=true)
    (hp : ¬ HCParityPruned (hcGraphCNode i).2.1 r) :
    HCParityExit ((hcGraphCNode i).2.1,z) r := by
  rcases hg with h0|hpr|⟨hm,hs,hr⟩
  · rw [h0] at hb; simp at hb
  · exact False.elim (hp hpr)
  rcases support_bit_or _ _ _ z hm hb with hbit|hbit
  · rcases hs with h0|hpt
    · rw [h0] at hbit; simp at hbit
    · have hden := hd (hcParitySupportCData i r).2.1
      rw [hpt] at hden
      change MixedParityDense hcProfile center2Profile
        (phaseNodeExtend hcGraphCCert hcPhaseCNewNode (phaseOldLift i)) r at hden
      rw [phase_node_old] at hden
      exact old_C_mask_dense i z r hb hden
  · exact replacement_mask_sound _ z r _ hr hrep hbit

theorem parity_support_cover
    (hH : ∀ k, MixedParityDense hcProfile fullProfile
      (hcPhaseHNode (hcPhaseHDensePoint k).1) (hcPhaseHDensePoint k).2)
    (hC : ∀ k, MixedParityDense hcProfile center2Profile
      (hcPhaseCNode (hcPhaseCDensePoint k).1) (hcPhaseCDensePoint k).2)
    (hrep : ∀ j, HCParityReplacementGate j)
    (hHg : ∀ i r, HCParitySupportHGate i r)
    (hCg : ∀ i r, HCParitySupportCGate i r)
    (hHc : ∀ i z r, (hcParitySupportHData i r).1.testBit z.val=true → OldHParityCompatible i z r) :
    HCParityCover := by
  have hrep' j := replacement_gate_sound j hH hC (hrep j)
  apply hc_parity_cover_from_old_masks
  · intro a h c z r i hi hb he
    rw [← hi]
    exact hc_H_support_sound i z r hH hrep' (hHg i r) hb
      (by rw [hi]; exact hc_eligible_not_pruned a h c z r he) (hHc i z r)
  · intro a h c z r i hi hb he
    rw [← hi]
    exact hc_C_support_sound i z r hC hrep' (hCg i r) hb
      (by rw [hi]; exact hc_eligible_not_pruned a h c z r he)

#print axioms hc_eligible_not_pruned
#print axioms replacement_gate_sound
#print axioms replacement_mask_sound
#print axioms support_bit_or
#print axioms hc_H_support_sound
#print axioms hc_C_support_sound
#print axioms parity_support_cover
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
