import P196.Boundaries.Scalar240.ClosingEdge239.Row239JointCertificate

/-! Bind the exact frozen row239 support certificate to an original capsB
assignment. The frozen masks remain explicit hypotheses. No branch coverage,
new constructor decision, live-state migration or global exclusion is asserted. -/
namespace W20ScalarT240.Row239Application
open Agent2Exterior JointChargeSupport Row239JointCertificate

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def DomainsFit (rows : List (List Nat)) : Prop :=
  ∀ j, j < width → ∀ k, k < 8 →
    allowed j k ((physicalRow sourceRow
      (rows.getD sourceRow []) (rows.getD targetRow []) j).getD k 0) = true

private theorem actual_edge (rows : List (List Nat))
    (hc : capsB width rows = true) :
    edgeB width sourceRow (rows.getD sourceRow []) (rows.getD targetRow []) = true := by
  simp only [capsB, Bool.and_eq_true, decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 sourceRow (by decide)

private theorem actual_charge (rows : List (List Nat))
    (hc : capsB width rows = true) :
    alternatingSum (rows.getD sourceRow []) % 11 = (prescribedSourceCharge : Int) := by
  have he := caps_phase_charge width rows hc sourceRow (by decide)
  obtain ⟨_, _, _, _, _, _, hcharge⟩ := source_scope_checked
  exact he.trans hcharge

/-- Every field of the actual closing edge survives the exact frozen filter. -/
theorem actual_field_survives (rows : List (List Nat))
    (hc : capsB width rows = true) (hm : DomainsFit rows)
    (j : Nat) (hj : j < width) (k : Fin 8) :
    (physicalRow sourceRow (rows.getD sourceRow []) (rows.getD targetRow []) j).getD k.val 0 ∈
      supportedValues width prescribedSourceCharge allowed physicalStarts physicalEnds j k := by
  obtain ⟨_, _, _, hclock, _, _, _⟩ := source_scope_checked
  exact edge_joint_value_survives_four width sourceRow
    (rows.getD sourceRow []) (rows.getD targetRow []) (actual_edge rows hc)
    hclock prescribedSourceCharge (actual_charge rows hc) allowed hm j hj k

/-- The eight forbidden odd values cannot occur at actual row0 coefficient8
when every actual field satisfies the frozen input domains. -/
theorem original_target8_exclusion (rows : List (List Nat))
    (hc : capsB width rows = true) (hm : DomainsFit rows)
    (v : Nat) (hv : v ∈ excludedTarget8) :
    (rows.getD targetRow []).getD 8 0 ≠ v := by
  have hs := actual_field_survives rows hc hm 8 (by decide) (7 : Fin 8)
  change (rows.getD targetRow []).getD 8 0 ∈ target8Values at hs
  intro he
  rw [he] at hs
  exact target8_exclusions v hv hs

/-- The second exact cut excludes1 and12 at actual row0 coefficient9
under the same complete-domain hypotheses. -/
theorem original_target9_exclusion (rows : List (List Nat))
    (hc : capsB width rows = true) (hm : DomainsFit rows)
    (v : Nat) (hv : v ∈ excludedTarget9) :
    (rows.getD targetRow []).getD 9 0 ≠ v := by
  have hs := actual_field_survives rows hc hm 9 (by decide) (7 : Fin 8)
  change (rows.getD targetRow []).getD 9 0 ∈ target9Values at hs
  intro he
  rw [he] at hs
  exact target9_exclusions v hv hs

#print axioms actual_field_survives
#print axioms original_target8_exclusion
#print axioms original_target9_exclusion
end W20ScalarT240.Row239Application
