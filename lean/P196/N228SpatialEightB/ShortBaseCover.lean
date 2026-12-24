import P196.N228SpatialEightB.BaseCheck

/-! Consume a kernel-checked finite prefix base together with the actual
root-domain membership supplied by the separate graph certificate. -/
namespace N228SpatialEightB
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Every coefficient of every actual free cap is bounded by18. -/
theorem rightCaps228_free_bound (R : Nat → List Nat) (s : Nat)
    (h : RightCaps228 R s) (t : Nat) (ht : t<228) : bounded (R t) := by
  intro x hx
  exact (h t ht).1 x (List.mem_append_right (word t s) hx)

/-- The retained prefix plus the actual last coefficient covers the
whole short root word. This conclusion still requires certified domain
membership; it cannot be inferred from the numerical file alone. -/
theorem no_right_caps228_of_prefix_base
    (D : List (List Nat)) (R : Nat → List Nat) (s k : Nat)
    (hwidth : (R 0).length=k+1)
    (hD : (R 0).take k∈D)
    (hcheck : D.all (fun p => (List.range 19).all
      (fun z => decide (rightRunB 8 0 s (p++[z])=false)))=true) :
    ¬RightCaps228 R s := by
  intro h
  have hd : ((R 0).drop k).length=1 := by
    rw [List.length_drop,hwidth]
    omega
  obtain ⟨z,hz⟩ := List.length_eq_one_iff.mp hd
  have hr : (R 0).take k++[z]=R 0 := by
    simpa only [hz] using List.take_append_drop k (R 0)
  have hb := rightCaps228_free_bound R s h 0 (by decide)
  have hzB : z<19 := by
    have hzM : z∈R 0 := by rw [←hr]; simp
    have hh := hb z hzM
    omega
  have hp := List.all_eq_true.mp hcheck ((R 0).take k) hD
  have hc : rightRunB 8 0 s ((R 0).take k++[z])=false :=
    of_decide_eq_true (List.all_eq_true.mp hp z (List.mem_range.mpr hzB))
  have ht := root_eight_steps_required R s h
  rw [←hr,hc] at ht
  contradiction

#print axioms rightCaps228_free_bound
#print axioms no_right_caps228_of_prefix_base
end N228SpatialEightB
