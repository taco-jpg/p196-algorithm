import P196.X07AdaptiveZeros.PhaseThreePrefix

/-! The accepted width-three closure already supplies an allowed outer-12
prefix. Only two stored memberships and their code identities are checked;
the existing strong-connectivity theorem supplies the relaxed entry path. -/
#eval IO.FS.writeFile "/tmp/p196_outer_twelve_zero_issue_frontier/diag_imported" "imported"
namespace X07AdaptiveZeros.OuterTwelveAllowed
open SevenColumnProjection Agent124.CodeCert Agent124.FwdW3
open X07AdaptiveZeros.OuterThreeReachable
set_option Elab.async false
set_option maxRecDepth 10000

theorem initial_and_allowed_membership :
    (lookupC fset 9947).isSome=true ∧
    (lookupC fset 11226).isSome=true := by
  decide +kernel

#eval IO.FS.writeFile "/tmp/p196_outer_twelve_zero_issue_frontier/diag_members" "members"

private theorem initial_and_allowed_codes :
    decode 9947=phase16Prefix ∧ decode 11226=[12,1,16] := by
  decide +kernel

#eval IO.FS.writeFile "/tmp/p196_outer_twelve_zero_issue_frontier/diag_codes" "codes"

theorem phase16_reaches_twelve_one_sixteen :
    Sprint.Agent03.Reach phase16Prefix [12,1,16] := by
  have hclosed : Sprint.Agent02.ClosedK 3 (Sprint.Agent03.Reach phase16Prefix) := by
    intro w hw _ _ e he
    exact Sprint.Agent03.Reach.step e (by omega) hw
  have hstart : Sprint.Agent03.Reach phase16Prefix (decode 9947) := by
    rw [initial_and_allowed_codes.1]
    exact Sprint.Agent03.Reach.refl
  have h := Sprint.Agent02.W3.fset_connected
    (c₁:=9947) (c₂:=11226) hclosed
    initial_and_allowed_membership.1 initial_and_allowed_membership.2 hstart
  rwa [initial_and_allowed_codes.2] at h

#eval IO.FS.writeFile "/tmp/p196_outer_twelve_zero_issue_frontier/diag_reach" "reach"

/-- The starting prefix is actual; the subsequent path remains relaxed. -/
theorem regular_prefix_reaches_twelve_one_sixteen (r : Nat) (hr : 20≤r) :
    Sprint.Agent03.Reach (wordPrefix (regularColumns r) 3) [12,1,16] := by
  rw [PhaseThreePrefix.regular_three_prefix r hr]
  exact phase16_reaches_twelve_one_sixteen

#print axioms initial_and_allowed_membership
#print axioms phase16_reaches_twelve_one_sixteen
#print axioms regular_prefix_reaches_twelve_one_sixteen
end X07AdaptiveZeros.OuterTwelveAllowed

