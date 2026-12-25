import P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch00
import P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch01
import P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch02
import P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch03
import P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch04
import P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch05
import P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch06
import P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch07
import P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch08
import P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch09
import P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch10
import P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch11
import P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch12
import P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch13
import P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch14
import P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch15
import P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch16
import P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch17
import P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch18
import P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch19
import P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch20
import P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch21
import P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch22
import P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch23

/-! All381 exact saved negative cases; no graph-completeness claim. -/
namespace UniformSixRelaxationProbe.LinkedSixNegativeCertificates

open UniformSixRelaxationProbe.SharedPredecessorSixLinkedSearch

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def rejectedCases : List (Nat × Ports) :=
  Batch00.rejectedCases ++
  Batch01.rejectedCases ++
  Batch02.rejectedCases ++
  Batch03.rejectedCases ++
  Batch04.rejectedCases ++
  Batch05.rejectedCases ++
  Batch06.rejectedCases ++
  Batch07.rejectedCases ++
  Batch08.rejectedCases ++
  Batch09.rejectedCases ++
  Batch10.rejectedCases ++
  Batch11.rejectedCases ++
  Batch12.rejectedCases ++
  Batch13.rejectedCases ++
  Batch14.rejectedCases ++
  Batch15.rejectedCases ++
  Batch16.rejectedCases ++
  Batch17.rejectedCases ++
  Batch18.rejectedCases ++
  Batch19.rejectedCases ++
  Batch20.rejectedCases ++
  Batch21.rejectedCases ++
  Batch22.rejectedCases ++
  Batch23.rejectedCases

private theorem append_search_false {xs ys : List (Nat × Ports)}
    (hx : ∀ q, q ∈ xs → search q.2 = false)
    (hy : ∀ q, q ∈ ys → search q.2 = false)
    (q : Nat × Ports) (hq : q ∈ xs ++ ys) :
    search q.2 = false := by
  exact Or.elim (List.mem_append.mp hq) (hx q) (hy q)

theorem all_search_false (q : Nat × Ports) (hq : q ∈ rejectedCases) :
    search q.2 = false := by
  exact (append_search_false Batch00.all_search_false
    (append_search_false Batch01.all_search_false
      (append_search_false Batch02.all_search_false
        (append_search_false Batch03.all_search_false
          (append_search_false Batch04.all_search_false
            (append_search_false Batch05.all_search_false
              (append_search_false Batch06.all_search_false
                (append_search_false Batch07.all_search_false
                  (append_search_false Batch08.all_search_false
                    (append_search_false Batch09.all_search_false
                      (append_search_false Batch10.all_search_false
                        (append_search_false Batch11.all_search_false
                          (append_search_false Batch12.all_search_false
                            (append_search_false Batch13.all_search_false
                              (append_search_false Batch14.all_search_false
                                (append_search_false Batch15.all_search_false
                                  (append_search_false Batch16.all_search_false
                                    (append_search_false Batch17.all_search_false
                                      (append_search_false Batch18.all_search_false
                                        (append_search_false Batch19.all_search_false
                                          (append_search_false Batch20.all_search_false
                                            (append_search_false Batch21.all_search_false
                                              (append_search_false Batch22.all_search_false
                                                (Batch23.all_search_false)))))))))))))))))))))))) q hq

theorem all_not_supported (q : Nat × Ports) (hq : q ∈ rejectedCases) :
    ¬ SupportedFor q.2 :=
  (search_eq_false_iff_not_supported q.2).1 (all_search_false q hq)

#print axioms UniformSixRelaxationProbe.LinkedSixNegativeCertificates.all_search_false
#print axioms UniformSixRelaxationProbe.LinkedSixNegativeCertificates.all_not_supported

end UniformSixRelaxationProbe.LinkedSixNegativeCertificates
