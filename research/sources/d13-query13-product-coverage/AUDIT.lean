import P196.UniformSixRelaxationProbe.FiniteTenRowProductSuccessorCoverage

namespace UniformSixRelaxationProbe.FiniteTenRowProductSuccessorCoverage.ImportAudit

set_option autoImplicit false
set_option Elab.async false

example {bCount qCount : Nat}
    (P : FiniteRetainedHistoryFold.Table bCount qCount)
    (parentOutgoing : Fin P.count → List (Fin P.count))
    (observe : Fin bCount → FiniteFourteenStateEightWordMonitor.Observation) (D : Product P)
    (u : Fin D.count)
    (cert : RowCertificate P parentOutgoing observe D u)
    (r : Fin P.count) (hr : r∈parentOutgoing (D.parent u))
    (ha : FiniteTenRowGapMonitor.packedMonitorOK (D.after u) (incoming P observe r)) :
    ∃ v : Fin D.count, v∈D.outgoing u ∧ D.parent v=r ∧
      D.after v=FiniteTenRowGapMonitor.packedDelta (D.after u) (incoming P observe r) := by
  exact row_certificate_successor P parentOutgoing observe D u cert r hr ha

example {bCount qCount : Nat}
    (P : FiniteRetainedHistoryFold.Table bCount qCount)
    (parentOutgoing : Fin P.count → List (Fin P.count))
    (observe : Fin bCount → FiniteFourteenStateEightWordMonitor.Observation) (D : Product P)
    (u : Fin D.count)
    (cert : RowCertificate P parentOutgoing observe D u)
    (v : Fin D.count) (hv : v∈D.outgoing u) :
    D.parent v∈parentOutgoing (D.parent u) ∧
      FiniteTenRowGapMonitor.packedMonitorOK (D.after u) (incoming P observe (D.parent v)) ∧
      D.after v=FiniteTenRowGapMonitor.packedDelta (D.after u) (incoming P observe (D.parent v)) := by
  exact row_certificate_arrow P parentOutgoing observe D u cert v hv

example {bCount qCount : Nat}
    (P : FiniteRetainedHistoryFold.Table bCount qCount)
    (parentOutgoing : Fin P.count → List (Fin P.count))
    (observe : Fin bCount → FiniteFourteenStateEightWordMonitor.Observation) (D : Product P)
    (baseEdge : Fin bCount → Fin bCount → Prop)
    (windowOK : FiniteRetainedHistoryFold.Word bCount → Fin bCount → Prop)
    (oldMonitorOK : Fin qCount → Fin bCount → Prop)
    (oldDelta : Fin qCount → Fin bCount → Fin qCount)
    (edges : ParentEdgesAgree P parentOutgoing)
    (rows : RowsCertified P parentOutgoing observe D)
    (parentComplete :
      FiniteRetainedHistoryFold.SuccessorComplete P baseEdge windowOK oldMonitorOK oldDelta) :
    FiniteRetainedHistoryFold.SuccessorComplete (productTable D) baseEdge windowOK
      (jointMonitorOK oldMonitorOK observe) (jointDelta oldDelta observe) := by
  exact product_successor_complete P parentOutgoing observe D baseEdge windowOK oldMonitorOK oldDelta edges rows parentComplete

example {bCount qCount : Nat}
    (P : FiniteRetainedHistoryFold.Table bCount qCount)
    (parentOutgoing : Fin P.count → List (Fin P.count))
    (observe : Fin bCount → FiniteFourteenStateEightWordMonitor.Observation) (D : Product P)
    (baseEdge : Fin bCount → Fin bCount → Prop)
    (windowOK : FiniteRetainedHistoryFold.Word bCount → Fin bCount → Prop)
    (oldMonitorOK : Fin qCount → Fin bCount → Prop)
    (oldDelta : Fin qCount → Fin bCount → Fin qCount)
    (allowedReset : JointState qCount → Prop)
    (seed : JointState qCount) (a : Nat → Fin bCount) (n : Nat)
    (edges : ParentEdgesAgree P parentOutgoing)
    (rows : RowsCertified P parentOutgoing observe D)
    (parentComplete :
      FiniteRetainedHistoryFold.SuccessorComplete P baseEdge windowOK oldMonitorOK oldDelta)
    (entry : FiniteRetainedHistoryFold.Entry (productTable D) (jointDelta oldDelta observe)
      allowedReset seed a)
    (base : ∀ j, j<n → baseEdge (a (j+4)) (a (j+5)))
    (windows : ∀ j, j<n → windowOK (FiniteRetainedHistoryFold.window a j) (a (j+5)))
    (monitors : ∀ j, j<n →
      jointMonitorOK oldMonitorOK observe
        (FiniteRetainedHistoryFold.scan (jointDelta oldDelta observe) seed a (j+5)) (a (j+5))) :
    ∃ f : Nat → Fin D.count,
      FiniteRetainedHistoryFold.Lifted (productTable D) (jointDelta oldDelta observe) seed a n f := by
  exact finite_product_fold P parentOutgoing observe D baseEdge windowOK oldMonitorOK oldDelta allowedReset seed a n edges rows parentComplete entry base windows monitors

example {qCount : Nat}
    (D : Query13.Data qCount)
    (baseEdge : Fin 159 → Fin 159 → Prop)
    (windowOK : FiniteRetainedHistoryFold.Word 159 → Fin 159 → Prop)
    (oldMonitorOK : Fin qCount → Fin 159 → Prop)
    (oldDelta : Fin qCount → Fin 159 → Fin qCount)
    (cert : Query13.Certificate D)
    (parentComplete : FiniteRetainedHistoryFold.SuccessorComplete (Query13.parentTable D.parentData)
      baseEdge windowOK oldMonitorOK oldDelta) :
    FiniteRetainedHistoryFold.SuccessorComplete (productTable D.product) baseEdge windowOK
      (jointMonitorOK oldMonitorOK D.parentData.observe)
      (jointDelta oldDelta D.parentData.observe) := by
  exact Query13.certificate_successor_complete D baseEdge windowOK oldMonitorOK oldDelta cert parentComplete

#print axioms UniformSixRelaxationProbe.FiniteTenRowProductSuccessorCoverage.row_certificate_successor
#print axioms UniformSixRelaxationProbe.FiniteTenRowProductSuccessorCoverage.row_certificate_arrow
#print axioms UniformSixRelaxationProbe.FiniteTenRowProductSuccessorCoverage.product_successor_complete
#print axioms UniformSixRelaxationProbe.FiniteTenRowProductSuccessorCoverage.finite_product_fold
#print axioms UniformSixRelaxationProbe.FiniteTenRowProductSuccessorCoverage.Query13.certificate_successor_complete

end UniformSixRelaxationProbe.FiniteTenRowProductSuccessorCoverage.ImportAudit
