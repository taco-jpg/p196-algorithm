import HCParityMaskConsumer
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000

def overrideHIndex (b : Fin (223*29)) : Nat :=
  let (a,h) := unpack fullHead29.positive b
  fullRankIndex a h
def overrideKeys : List Nat := hcParityOverrides.map Prod.fst
def actualHOverride (b : Fin (223*29)) (z : Fin 11) (r : Fin 2) : Nat :=
  hcParityOverride (overrideHIndex b) z.val r.val

theorem hc_rankHP_eq_override (b : FinalCell (223*29)) (r : Fin 2) :
    hcRankHP b r=max (hcRankH b) (actualHOverride b.1 b.2 r) := rfl

theorem override_zero_of_no_key (i z r : Nat) (h : i∉overrideKeys) :
    hcParityOverride i z r=0 := by
  unfold hcParityOverride
  have hn : (hcParityOverrides.find? (fun a => a.1==i && a.2.1==z && a.2.2.1==r))=none := by
    apply List.find?_eq_none.mpr
    intro a ha he
    have hi : a.1=i := by
      simp only [Bool.and_eq_true,beq_iff_eq] at he
      exact he.1.1
    exact h (List.mem_map.mpr ⟨a,ha,hi⟩)
  rw [hn]
  rfl

/-- At a quiet target prefix, neither zero extra nor ANY legal one-letter
    extra can enter a raised target rank. Checked once per used prefix. -/
def QuietH (b : Fin (223*29)) : Prop :=
  overrideHIndex b∉overrideKeys ∧
  ∀ q : Fin 19, overrideHIndex (fullProfile.step b q.val)∉overrideKeys
instance quietHDec (b : Fin (223*29)) : Decidable (QuietH b) := by unfold QuietH; infer_instance

theorem native_finish_extra_lt : ∀ (i : Fin 45) (z : Fin 11), ∀ row∈finishRows i.val z.val,
    ∀ e∈row.extra.toList, e<19 := by decide +kernel

theorem quiet_run_override_zero (b : Fin (223*29)) (z : Fin 11) (r : Fin 2)
    (h : QuietH b) (row : FinishRow) (he : ∀ e∈row.extra.toList,e<19) :
    actualHOverride (fullProfile.run b row.extra.toList) z r=0 := by
  cases hh : row.extra with
  | none =>
    unfold actualHOverride
    rw [Option.toList,DFA.run_nil]
    exact override_zero_of_no_key _ _ _ h.1
  | some e =>
    have he' : e<19 := he e (by simp [hh])
    unfold actualHOverride
    rw [Option.toList,DFA.run_cons,DFA.run_nil]
    exact override_zero_of_no_key _ _ _ (h.2 ⟨e,he'⟩)

theorem old_H_lower_to_new (i : Fin HCGraphHCount) (z : Fin 11) (r : Fin 2)
    (row : FinishRow) (hs : row.slot<11) (hl : hcGraphHLowerRow i z row=true)
    (hov : actualHOverride (fullProfile.run (hcGraphHNode i).2.2 row.extra.toList)
      ⟨row.slot,hs⟩ (rowParity r row)=0 ∨
      actualHOverride (fullProfile.run (hcGraphHNode i).2.2 row.extra.toList)
        ⟨row.slot,hs⟩ (rowParity r row)<hcMinRankP ((hcGraphHNode i).2.1,z) r) :
    hcRankHP (fullProfile.run (hcGraphHNode i).2.2 row.extra.toList,⟨row.slot,hs⟩) (rowParity r row)
      <hcMinRankP ((hcGraphHNode i).2.1,z) r := by
  unfold hcGraphHLowerRow at hl
  rw [dif_pos hs] at hl
  have ho := Nat.lt_of_lt_of_le (of_decide_eq_true hl)
    (hc_old_min_le_parity ((hcGraphHNode i).2.1,z) r)
  rw [hc_rankHP_eq_override]
  apply Nat.max_lt.mpr
  refine ⟨ho,?_⟩
  rcases hov with h0|h1
  · rw [h0]
    omega
  · exact h1

theorem quiet_old_H_compatible (i : Fin HCGraphHCount) (z : Fin 11) (r : Fin 2)
    (hq : QuietH (hcGraphHNode i).2.2) : OldHParityCompatible i z r := by
  intro row hr hs hl
  exact old_H_lower_to_new i z r row hs hl (Or.inl
    (quiet_run_override_zero _ _ _ hq row (native_finish_extra_lt (hcGraphHNode i).1 z row hr)))

/-- At a risky prefix, only actual nonzero sparse overrides require a
    numeric rank check. Old unraised rows need no rechecking. -/
def RiskHBitGate (i : Fin HCGraphHCount) (z : Fin 11) (r : Fin 2) : Prop :=
  ∀ row∈finishRows (hcGraphHNode i).1.val z.val,
    if hs : row.slot<11 then
      let o := actualHOverride (fullProfile.run (hcGraphHNode i).2.2 row.extra.toList)
        ⟨row.slot,hs⟩ (rowParity r row)
      o=0 ∨ hcGraphHLowerRow i z row=false ∨ o<hcMinRankP ((hcGraphHNode i).2.1,z) r
    else True
instance riskHBitDec (i : Fin HCGraphHCount) (z : Fin 11) (r : Fin 2) :
    Decidable (RiskHBitGate i z r) := by unfold RiskHBitGate; infer_instance

theorem risk_H_compatible (i : Fin HCGraphHCount) (z : Fin 11) (r : Fin 2)
    (h : RiskHBitGate i z r) : OldHParityCompatible i z r := by
  intro row hr hs hl
  have hg := h row hr
  rw [dif_pos hs] at hg
  rcases hg with h0|hfail|h1
  · exact old_H_lower_to_new i z r row hs hl (Or.inl h0)
  · rw [hl] at hfail
    contradiction
  · exact old_H_lower_to_new i z r row hs hl (Or.inr h1)

#print axioms hc_rankHP_eq_override
#print axioms override_zero_of_no_key
#print axioms native_finish_extra_lt
#print axioms quiet_run_override_zero
#print axioms old_H_lower_to_new
#print axioms quiet_old_H_compatible
#print axioms risk_H_compatible
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
