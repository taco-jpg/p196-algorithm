import P196.Boundaries.Scalar240.FifthColumn.FifthFiniteData

/-! Each declaration checks one complete nineteen-value coefficient fiber.
The final theorem covers exactly the retained Fourth seed list at phase 2. -/
namespace W20ScalarT240.FifthCertificates.P2
set_option autoImplicit false
set_option maxHeartbeats 256000000
set_option maxRecDepth 20000
set_option Elab.async false

private theorem node_1985 : ∀ w : Fin 19,
    fifthNodeCertified 2 (19*1985+w.val)=true := by decide +kernel

private theorem node_1986 : ∀ w : Fin 19,
    fifthNodeCertified 2 (19*1986+w.val)=true := by decide +kernel

private theorem node_1987 : ∀ w : Fin 19,
    fifthNodeCertified 2 (19*1987+w.val)=true := by decide +kernel

private theorem node_1988 : ∀ w : Fin 19,
    fifthNodeCertified 2 (19*1988+w.val)=true := by decide +kernel

private theorem node_1990 : ∀ w : Fin 19,
    fifthNodeCertified 2 (19*1990+w.val)=true := by decide +kernel

private theorem node_1991 : ∀ w : Fin 19,
    fifthNodeCertified 2 (19*1991+w.val)=true := by decide +kernel

private theorem node_1992 : ∀ w : Fin 19,
    fifthNodeCertified 2 (19*1992+w.val)=true := by decide +kernel

private theorem node_1993 : ∀ w : Fin 19,
    fifthNodeCertified 2 (19*1993+w.val)=true := by decide +kernel

private theorem node_2075 : ∀ w : Fin 19,
    fifthNodeCertified 2 (19*2075+w.val)=true := by decide +kernel

private theorem node_2076 : ∀ w : Fin 19,
    fifthNodeCertified 2 (19*2076+w.val)=true := by decide +kernel

private theorem node_2114 : ∀ w : Fin 19,
    fifthNodeCertified 2 (19*2114+w.val)=true := by decide +kernel

private theorem node_2115 : ∀ w : Fin 19,
    fifthNodeCertified 2 (19*2115+w.val)=true := by decide +kernel

private theorem node_2116 : ∀ w : Fin 19,
    fifthNodeCertified 2 (19*2116+w.val)=true := by decide +kernel

private theorem node_5156 : ∀ w : Fin 19,
    fifthNodeCertified 2 (19*5156+w.val)=true := by decide +kernel

private theorem node_5158 : ∀ w : Fin 19,
    fifthNodeCertified 2 (19*5158+w.val)=true := by decide +kernel

private theorem node_5162 : ∀ w : Fin 19,
    fifthNodeCertified 2 (19*5162+w.val)=true := by decide +kernel

private theorem node_5163 : ∀ w : Fin 19,
    fifthNodeCertified 2 (19*5163+w.val)=true := by decide +kernel

private theorem node_5164 : ∀ w : Fin 19,
    fifthNodeCertified 2 (19*5164+w.val)=true := by decide +kernel

private theorem node_5165 : ∀ w : Fin 19,
    fifthNodeCertified 2 (19*5165+w.val)=true := by decide +kernel

private theorem node_5196 : ∀ w : Fin 19,
    fifthNodeCertified 2 (19*5196+w.val)=true := by decide +kernel

private theorem node_5201 : ∀ w : Fin 19,
    fifthNodeCertified 2 (19*5201+w.val)=true := by decide +kernel

private theorem node_5202 : ∀ w : Fin 19,
    fifthNodeCertified 2 (19*5202+w.val)=true := by decide +kernel

private theorem node_5203 : ∀ w : Fin 19,
    fifthNodeCertified 2 (19*5203+w.val)=true := by decide +kernel

private theorem node_5324 : ∀ w : Fin 19,
    fifthNodeCertified 2 (19*5324+w.val)=true := by decide +kernel

private theorem node_5325 : ∀ w : Fin 19,
    fifthNodeCertified 2 (19*5325+w.val)=true := by decide +kernel

private theorem node_5326 : ∀ w : Fin 19,
    fifthNodeCertified 2 (19*5326+w.val)=true := by decide +kernel

private theorem node_5327 : ∀ w : Fin 19,
    fifthNodeCertified 2 (19*5327+w.val)=true := by decide +kernel

private theorem node_5333 : ∀ w : Fin 19,
    fifthNodeCertified 2 (19*5333+w.val)=true := by decide +kernel

private theorem node_5334 : ∀ w : Fin 19,
    fifthNodeCertified 2 (19*5334+w.val)=true := by decide +kernel

private theorem node_5335 : ∀ w : Fin 19,
    fifthNodeCertified 2 (19*5335+w.val)=true := by decide +kernel

private theorem node_5336 : ∀ w : Fin 19,
    fifthNodeCertified 2 (19*5336+w.val)=true := by decide +kernel

private theorem node_5363 : ∀ w : Fin 19,
    fifthNodeCertified 2 (19*5363+w.val)=true := by decide +kernel

private theorem node_5364 : ∀ w : Fin 19,
    fifthNodeCertified 2 (19*5364+w.val)=true := by decide +kernel

private theorem node_5365 : ∀ w : Fin 19,
    fifthNodeCertified 2 (19*5365+w.val)=true := by decide +kernel

private theorem node_5372 : ∀ w : Fin 19,
    fifthNodeCertified 2 (19*5372+w.val)=true := by decide +kernel

private theorem node_5373 : ∀ w : Fin 19,
    fifthNodeCertified 2 (19*5373+w.val)=true := by decide +kernel

private theorem node_5374 : ∀ w : Fin 19,
    fifthNodeCertified 2 (19*5374+w.val)=true := by decide +kernel

theorem seed_checked (a : Nat) (ha : a∈fourthDomain 8 2) :
    ∀ w : Fin 19, fifthNodeCertified 2 (19*a+w.val)=true := by
  change a∈[1985,1986,1987,1988,1990,1991,1992,1993,2075,2076,2114,2115,2116,5156,5158,5162,5163,5164,5165,5196,5201,5202,5203,5324,5325,5326,5327,5333,5334,5335,5336,5363,5364,5365,5372,5373,5374] at ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact node_1985
  · exact node_1986
  · exact node_1987
  · exact node_1988
  · exact node_1990
  · exact node_1991
  · exact node_1992
  · exact node_1993
  · exact node_2075
  · exact node_2076
  · exact node_2114
  · exact node_2115
  · exact node_2116
  · exact node_5156
  · exact node_5158
  · exact node_5162
  · exact node_5163
  · exact node_5164
  · exact node_5165
  · exact node_5196
  · exact node_5201
  · exact node_5202
  · exact node_5203
  · exact node_5324
  · exact node_5325
  · exact node_5326
  · exact node_5327
  · exact node_5333
  · exact node_5334
  · exact node_5335
  · exact node_5336
  · exact node_5363
  · exact node_5364
  · exact node_5365
  · exact node_5372
  · exact node_5373
  · exact node_5374

#print axioms seed_checked
end W20ScalarT240.FifthCertificates.P2
