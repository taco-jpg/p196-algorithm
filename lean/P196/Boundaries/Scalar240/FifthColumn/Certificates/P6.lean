import P196.Boundaries.Scalar240.FifthColumn.FifthFiniteData

/-! Each declaration checks one complete nineteen-value coefficient fiber.
The final theorem covers exactly the retained Fourth seed list at phase 6. -/
namespace W20ScalarT240.FifthCertificates.P6
set_option autoImplicit false
set_option maxHeartbeats 256000000
set_option maxRecDepth 20000
set_option Elab.async false

private theorem node_2964 : ∀ w : Fin 19,
    fifthNodeCertified 6 (19*2964+w.val)=true := by decide +kernel

private theorem node_2966 : ∀ w : Fin 19,
    fifthNodeCertified 6 (19*2966+w.val)=true := by decide +kernel

private theorem node_2967 : ∀ w : Fin 19,
    fifthNodeCertified 6 (19*2967+w.val)=true := by decide +kernel

private theorem node_2969 : ∀ w : Fin 19,
    fifthNodeCertified 6 (19*2969+w.val)=true := by decide +kernel

private theorem node_2975 : ∀ w : Fin 19,
    fifthNodeCertified 6 (19*2975+w.val)=true := by decide +kernel

private theorem node_2976 : ∀ w : Fin 19,
    fifthNodeCertified 6 (19*2976+w.val)=true := by decide +kernel

private theorem node_2978 : ∀ w : Fin 19,
    fifthNodeCertified 6 (19*2978+w.val)=true := by decide +kernel

private theorem node_3043 : ∀ w : Fin 19,
    fifthNodeCertified 6 (19*3043+w.val)=true := by decide +kernel

private theorem node_3044 : ∀ w : Fin 19,
    fifthNodeCertified 6 (19*3044+w.val)=true := by decide +kernel

private theorem node_3045 : ∀ w : Fin 19,
    fifthNodeCertified 6 (19*3045+w.val)=true := by decide +kernel

private theorem node_3048 : ∀ w : Fin 19,
    fifthNodeCertified 6 (19*3048+w.val)=true := by decide +kernel

private theorem node_3049 : ∀ w : Fin 19,
    fifthNodeCertified 6 (19*3049+w.val)=true := by decide +kernel

private theorem node_3052 : ∀ w : Fin 19,
    fifthNodeCertified 6 (19*3052+w.val)=true := by decide +kernel

private theorem node_3053 : ∀ w : Fin 19,
    fifthNodeCertified 6 (19*3053+w.val)=true := by decide +kernel

private theorem node_3054 : ∀ w : Fin 19,
    fifthNodeCertified 6 (19*3054+w.val)=true := by decide +kernel

private theorem node_3057 : ∀ w : Fin 19,
    fifthNodeCertified 6 (19*3057+w.val)=true := by decide +kernel

private theorem node_3058 : ∀ w : Fin 19,
    fifthNodeCertified 6 (19*3058+w.val)=true := by decide +kernel

private theorem node_3135 : ∀ w : Fin 19,
    fifthNodeCertified 6 (19*3135+w.val)=true := by decide +kernel

private theorem node_3137 : ∀ w : Fin 19,
    fifthNodeCertified 6 (19*3137+w.val)=true := by decide +kernel

private theorem node_3138 : ∀ w : Fin 19,
    fifthNodeCertified 6 (19*3138+w.val)=true := by decide +kernel

private theorem node_3140 : ∀ w : Fin 19,
    fifthNodeCertified 6 (19*3140+w.val)=true := by decide +kernel

private theorem node_3144 : ∀ w : Fin 19,
    fifthNodeCertified 6 (19*3144+w.val)=true := by decide +kernel

private theorem node_3214 : ∀ w : Fin 19,
    fifthNodeCertified 6 (19*3214+w.val)=true := by decide +kernel

private theorem node_3215 : ∀ w : Fin 19,
    fifthNodeCertified 6 (19*3215+w.val)=true := by decide +kernel

private theorem node_3216 : ∀ w : Fin 19,
    fifthNodeCertified 6 (19*3216+w.val)=true := by decide +kernel

private theorem node_3219 : ∀ w : Fin 19,
    fifthNodeCertified 6 (19*3219+w.val)=true := by decide +kernel

private theorem node_3223 : ∀ w : Fin 19,
    fifthNodeCertified 6 (19*3223+w.val)=true := by decide +kernel

private theorem node_3224 : ∀ w : Fin 19,
    fifthNodeCertified 6 (19*3224+w.val)=true := by decide +kernel

private theorem node_6224 : ∀ w : Fin 19,
    fifthNodeCertified 6 (19*6224+w.val)=true := by decide +kernel

private theorem node_6225 : ∀ w : Fin 19,
    fifthNodeCertified 6 (19*6225+w.val)=true := by decide +kernel

private theorem node_6227 : ∀ w : Fin 19,
    fifthNodeCertified 6 (19*6227+w.val)=true := by decide +kernel

private theorem node_6298 : ∀ w : Fin 19,
    fifthNodeCertified 6 (19*6298+w.val)=true := by decide +kernel

private theorem node_6306 : ∀ w : Fin 19,
    fifthNodeCertified 6 (19*6306+w.val)=true := by decide +kernel

private theorem node_6307 : ∀ w : Fin 19,
    fifthNodeCertified 6 (19*6307+w.val)=true := by decide +kernel

private theorem node_6384 : ∀ w : Fin 19,
    fifthNodeCertified 6 (19*6384+w.val)=true := by decide +kernel

theorem seed_checked (a : Nat) (ha : a∈fourthDomain 8 6) :
    ∀ w : Fin 19, fifthNodeCertified 6 (19*a+w.val)=true := by
  change a∈[2964,2966,2967,2969,2975,2976,2978,3043,3044,3045,3048,3049,3052,3053,3054,3057,3058,3135,3137,3138,3140,3144,3214,3215,3216,3219,3223,3224,6224,6225,6227,6298,6306,6307,6384] at ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact node_2964
  · exact node_2966
  · exact node_2967
  · exact node_2969
  · exact node_2975
  · exact node_2976
  · exact node_2978
  · exact node_3043
  · exact node_3044
  · exact node_3045
  · exact node_3048
  · exact node_3049
  · exact node_3052
  · exact node_3053
  · exact node_3054
  · exact node_3057
  · exact node_3058
  · exact node_3135
  · exact node_3137
  · exact node_3138
  · exact node_3140
  · exact node_3144
  · exact node_3214
  · exact node_3215
  · exact node_3216
  · exact node_3219
  · exact node_3223
  · exact node_3224
  · exact node_6224
  · exact node_6225
  · exact node_6227
  · exact node_6298
  · exact node_6306
  · exact node_6307
  · exact node_6384

#print axioms seed_checked
end W20ScalarT240.FifthCertificates.P6
