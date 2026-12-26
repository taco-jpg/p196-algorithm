import P196.W20ScalarT240.Terminal53Caps
import P196.W20ScalarT240.WidthFive
import P196.W20ScalarT240.ThirdGraph

/-!
Width-five overlap of two already verified necessary domains.
At width five, the outer third/fourth coefficients are exactly the
scalar-side third/penultimate pair. The accepted phase47 outer domain
and phase11 scalar-side pair domain are disjoint on those same cells.
No graph, pruning computation, cap census, or physical rule is changed.
SOURCE ONLY: canonical compilation, replay, and endpoint audit pending.
-/
namespace W20ScalarT240
open PrefixWindow45.Terminal53

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

private theorem terminal47_pair_disjoint (Q : List Nat)
    (ho : Q.take 4 ∈ terminalDomain 47)
    (hi : pairCode (Q.getD 2 0) (Q.getD 3 0) ∈ thirdDomain 4 11) :
    False := by
  have htable : (terminalDomain 47).all
      (fun P => decide
        (pairCode (P.getD 2 0) (P.getD 3 0) ∉ thirdDomain 4 11)) = true := by
    decide +kernel
  have hnot := of_decide_eq_true
    (List.all_eq_true.mp htable (Q.take 4) ho)
  apply hnot
  simpa only [List.getD_eq_getElem?_getD,
    List.getElem?_take_of_lt (by decide : 2 < 4),
    List.getElem?_take_of_lt (by decide : 3 < 4)] using hi

/-- Every original accepted W20 cap has width at least six. The overlap
uses only actual row47 and the two actual coordinates shared at width5. -/
theorem caps_width_six (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows = true) : 6 ≤ width := by
  have hw := caps_width_five width rows hc
  by_cases hsix : 6 ≤ width
  · exact hsix
  have hfive : width = 5 := by omega
  subst width
  have ho := (PrefixWindow45.Terminal53Caps.caps_offset_terminal_profile
    5 rows hc 0 (Or.inl rfl)) 47 (by decide) (by decide)
  change (rows.getD 47 []).take 4 ∈ terminalDomain 47 at ho
  have hi := caps_third_domains 5 rows hc 47 (by decide)
  change pairCode ((rows.getD 47 []).getD 2 0)
    ((rows.getD 47 []).getD 3 0) ∈ thirdDomain 4 11 at hi
  exact False.elim (terminal47_pair_disjoint (rows.getD 47 []) ho hi)

#print axioms caps_width_six
end W20ScalarT240
