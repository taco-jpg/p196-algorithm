import P196.Boundaries.Scalar240.PrefixWindows.PrefixWindowNoWidth

/-! A thin width exclusion from the existing outer and inner row domains.
The finite graph, pruning stages, and actual cap predicate are unchanged. -/
namespace W20ScalarT240
set_option autoImplicit false
set_option Elab.async false

private theorem second_of_phase45_triples (Q : List Nat)
    (h : Q.take 3 ∈ PrefixWindow45.triples45) :
    Q.getD 1 0 = 5 ∨ Q.getD 1 0 = 7 := by
  have htable : PrefixWindow45.triples45.all
      (fun P => decide (P.getD 1 0 = 5 ∨ P.getD 1 0 = 7)) = true := by
    decide +kernel
  have hs : (Q.take 3).getD 1 0 = 5 ∨ (Q.take 3).getD 1 0 = 7 :=
    of_decide_eq_true (List.all_eq_true.mp htable (Q.take 3) h)
  simpa only [List.getD_eq_getElem?_getD,
    List.getElem?_take_of_lt (show 1 < 3 from by decide)] using hs

/-- Width four identifies the actual third coefficient with the second.
The established outer and inner domains at original time45 are disjoint. -/
theorem caps_width_five (width : Nat) (rows : List (List Nat))
    (h : capsB width rows = true) : 5 ≤ width := by
  have hw := caps_width_four width rows h
  by_cases hfive : 5 ≤ width
  · exact hfive
  have hfour : width = 4 := by omega
  subst width
  have ho := PrefixWindow45.caps_phase45_triples_of_caps 4 rows h
    45 (by decide) (by decide)
  have hz : thirdDigit 4 (rows.getD 45 []) = 5 ∨
      thirdDigit 4 (rows.getD 45 []) = 7 := by
    simpa only [thirdDigit] using second_of_phase45_triples _ ho
  have hd := caps_third_domains 4 rows h 45 (by decide)
  change pairCode (thirdDigit 4 (rows.getD 45 []))
    (penultDigit 4 (rows.getD 45 [])) ∈ [199,200,201,202,205] at hd
  have hm := pairCode_mod (thirdDigit 4 (rows.getD 45 []))
    (penultDigit 4 (rows.getD 45 [])) (by omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hz with hz | hz <;>
    rcases hd with he | he | he | he | he <;> omega

#print axioms caps_width_five
end W20ScalarT240

