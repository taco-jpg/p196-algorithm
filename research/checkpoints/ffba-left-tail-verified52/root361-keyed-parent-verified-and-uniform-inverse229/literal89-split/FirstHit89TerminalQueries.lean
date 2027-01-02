import P196.OriginalCountObserver.FirstHit89QueryData
import P196.OriginalCountObserver.FirstHit89PrefixFamily

namespace P196.OriginalCountObserver.FirstHit89FibreCertificate

open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalCountObserver.StageThirtyThreeCompactMachine
open P196.OriginalCountObserver.StageThirtyThreeCompactExecution
open P196.OriginalCountObserver.StageThirtyThreeInverseCertificate
open P196.OriginalCountObserver.FixedDepthTwoImageProjection
open P196.OriginalCountObserver.FiniteFibreDecisionCertificate
open P196.OriginalCountObserver.FirstHit89
open P196.OriginalCountObserver.FirstHit89PrefixFamily

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 64000000

private theorem echo_forces_three (q : Query CompactNode) (m : Fin 9) (r : Fin 11)
    (hMass : ∀ a : Fin 9, q.allowed (.mass a) = true → a = m)
    (hResidue : ∀ a : Fin 11, q.allowed (.residue a) = true → a = r)
    (xs : List Nat) (hx : Eligible 3 xs)
    (ht : test q (run nextFast xs compactInitial) = true) :
    massObserver.run massObserver.start xs = m ∧
    residueObserver.run residueObserver.start xs = r := by
  have he := run_echo_members xs hx.2.1
  have hh := (test_exact q _).mp ht
  exact ⟨hMass _ (hh.1 _ he.1), hResidue _ (hh.1 _ he.2)⟩

theorem complete51 : Complete nextFast compactInitial 3 query51 answers51 := by
  apply terminal_family_three_checked query51 answers51 ⟨5, by decide⟩ ⟨1, by decide⟩
  · exact echo_forces_three query51 ⟨5, by decide⟩ ⟨1, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

theorem complete50 : Complete nextFast compactInitial 3 query50 answers50 := by
  apply terminal_family_three_checked query50 answers50 ⟨6, by decide⟩ ⟨0, by decide⟩
  · exact echo_forces_three query50 ⟨6, by decide⟩ ⟨0, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

theorem complete48 : Complete nextFast compactInitial 3 query48 answers48 := by
  apply terminal_family_three_checked query48 answers48 ⟨6, by decide⟩ ⟨2, by decide⟩
  · exact echo_forces_three query48 ⟨6, by decide⟩ ⟨2, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

theorem complete47 : Complete nextFast compactInitial 3 query47 answers47 := by
  apply terminal_family_three_checked query47 answers47 ⟨7, by decide⟩ ⟨1, by decide⟩
  · exact echo_forces_three query47 ⟨7, by decide⟩ ⟨1, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

theorem complete46 : Complete nextFast compactInitial 3 query46 answers46 := by
  apply terminal_family_three_checked query46 answers46 ⟨8, by decide⟩ ⟨0, by decide⟩
  · exact echo_forces_three query46 ⟨8, by decide⟩ ⟨0, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

theorem complete44 : Complete nextFast compactInitial 3 query44 answers44 := by
  apply terminal_family_three_checked query44 answers44 ⟨7, by decide⟩ ⟨3, by decide⟩
  · exact echo_forces_three query44 ⟨7, by decide⟩ ⟨3, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

theorem complete43 : Complete nextFast compactInitial 3 query43 answers43 := by
  apply terminal_family_three_checked query43 answers43 ⟨8, by decide⟩ ⟨2, by decide⟩
  · exact echo_forces_three query43 ⟨8, by decide⟩ ⟨2, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

theorem complete42 : Complete nextFast compactInitial 3 query42 answers42 := by
  apply terminal_family_three_checked query42 answers42 ⟨0, by decide⟩ ⟨1, by decide⟩
  · exact echo_forces_three query42 ⟨0, by decide⟩ ⟨1, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

theorem complete41 : Complete nextFast compactInitial 3 query41 answers41 := by
  apply terminal_family_three_checked query41 answers41 ⟨1, by decide⟩ ⟨0, by decide⟩
  · exact echo_forces_three query41 ⟨1, by decide⟩ ⟨0, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

theorem complete39 : Complete nextFast compactInitial 3 query39 answers39 := by
  apply terminal_family_three_checked query39 answers39 ⟨8, by decide⟩ ⟨4, by decide⟩
  · exact echo_forces_three query39 ⟨8, by decide⟩ ⟨4, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

theorem complete38 : Complete nextFast compactInitial 3 query38 answers38 := by
  apply terminal_family_three_checked query38 answers38 ⟨0, by decide⟩ ⟨3, by decide⟩
  · exact echo_forces_three query38 ⟨0, by decide⟩ ⟨3, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

theorem complete37 : Complete nextFast compactInitial 3 query37 answers37 := by
  apply terminal_family_three_checked query37 answers37 ⟨1, by decide⟩ ⟨2, by decide⟩
  · exact echo_forces_three query37 ⟨1, by decide⟩ ⟨2, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

theorem complete36 : Complete nextFast compactInitial 3 query36 answers36 := by
  apply terminal_family_three_checked query36 answers36 ⟨2, by decide⟩ ⟨1, by decide⟩
  · exact echo_forces_three query36 ⟨2, by decide⟩ ⟨1, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

theorem complete35 : Complete nextFast compactInitial 3 query35 answers35 := by
  apply terminal_family_three_checked query35 answers35 ⟨3, by decide⟩ ⟨0, by decide⟩
  · exact echo_forces_three query35 ⟨3, by decide⟩ ⟨0, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

theorem complete33 : Complete nextFast compactInitial 3 query33 answers33 := by
  apply terminal_family_three_checked query33 answers33 ⟨0, by decide⟩ ⟨5, by decide⟩
  · exact echo_forces_three query33 ⟨0, by decide⟩ ⟨5, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

theorem complete32 : Complete nextFast compactInitial 3 query32 answers32 := by
  apply terminal_family_three_checked query32 answers32 ⟨1, by decide⟩ ⟨4, by decide⟩
  · exact echo_forces_three query32 ⟨1, by decide⟩ ⟨4, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

theorem complete31 : Complete nextFast compactInitial 3 query31 answers31 := by
  apply terminal_family_three_checked query31 answers31 ⟨2, by decide⟩ ⟨3, by decide⟩
  · exact echo_forces_three query31 ⟨2, by decide⟩ ⟨3, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

theorem complete30 : Complete nextFast compactInitial 3 query30 answers30 := by
  apply terminal_family_three_checked query30 answers30 ⟨3, by decide⟩ ⟨2, by decide⟩
  · exact echo_forces_three query30 ⟨3, by decide⟩ ⟨2, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

theorem complete29 : Complete nextFast compactInitial 3 query29 answers29 := by
  apply terminal_family_three_checked query29 answers29 ⟨4, by decide⟩ ⟨1, by decide⟩
  · exact echo_forces_three query29 ⟨4, by decide⟩ ⟨1, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

theorem complete28 : Complete nextFast compactInitial 3 query28 answers28 := by
  apply terminal_family_three_checked query28 answers28 ⟨5, by decide⟩ ⟨0, by decide⟩
  · exact echo_forces_three query28 ⟨5, by decide⟩ ⟨0, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

theorem complete26 : Complete nextFast compactInitial 3 query26 answers26 := by
  apply terminal_family_three_checked query26 answers26 ⟨1, by decide⟩ ⟨6, by decide⟩
  · exact echo_forces_three query26 ⟨1, by decide⟩ ⟨6, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

theorem complete25 : Complete nextFast compactInitial 3 query25 answers25 := by
  apply terminal_family_three_checked query25 answers25 ⟨2, by decide⟩ ⟨5, by decide⟩
  · exact echo_forces_three query25 ⟨2, by decide⟩ ⟨5, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

theorem complete24 : Complete nextFast compactInitial 3 query24 answers24 := by
  apply terminal_family_three_checked query24 answers24 ⟨3, by decide⟩ ⟨4, by decide⟩
  · exact echo_forces_three query24 ⟨3, by decide⟩ ⟨4, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

theorem complete23 : Complete nextFast compactInitial 3 query23 answers23 := by
  apply terminal_family_three_checked query23 answers23 ⟨4, by decide⟩ ⟨3, by decide⟩
  · exact echo_forces_three query23 ⟨4, by decide⟩ ⟨3, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

theorem complete22 : Complete nextFast compactInitial 3 query22 answers22 := by
  apply terminal_family_three_checked query22 answers22 ⟨5, by decide⟩ ⟨2, by decide⟩
  · exact echo_forces_three query22 ⟨5, by decide⟩ ⟨2, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

theorem complete21 : Complete nextFast compactInitial 3 query21 answers21 := by
  apply terminal_family_three_checked query21 answers21 ⟨6, by decide⟩ ⟨1, by decide⟩
  · exact echo_forces_three query21 ⟨6, by decide⟩ ⟨1, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

theorem complete20 : Complete nextFast compactInitial 3 query20 answers20 := by
  apply terminal_family_three_checked query20 answers20 ⟨7, by decide⟩ ⟨0, by decide⟩
  · exact echo_forces_three query20 ⟨7, by decide⟩ ⟨0, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

theorem complete18 : Complete nextFast compactInitial 3 query18 answers18 := by
  apply terminal_family_three_checked query18 answers18 ⟨2, by decide⟩ ⟨7, by decide⟩
  · exact echo_forces_three query18 ⟨2, by decide⟩ ⟨7, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

theorem complete17 : Complete nextFast compactInitial 3 query17 answers17 := by
  apply terminal_family_three_checked query17 answers17 ⟨3, by decide⟩ ⟨6, by decide⟩
  · exact echo_forces_three query17 ⟨3, by decide⟩ ⟨6, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

theorem complete16 : Complete nextFast compactInitial 3 query16 answers16 := by
  apply terminal_family_three_checked query16 answers16 ⟨4, by decide⟩ ⟨5, by decide⟩
  · exact echo_forces_three query16 ⟨4, by decide⟩ ⟨5, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

theorem complete15 : Complete nextFast compactInitial 3 query15 answers15 := by
  apply terminal_family_three_checked query15 answers15 ⟨5, by decide⟩ ⟨4, by decide⟩
  · exact echo_forces_three query15 ⟨5, by decide⟩ ⟨4, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

theorem complete14 : Complete nextFast compactInitial 3 query14 answers14 := by
  apply terminal_family_three_checked query14 answers14 ⟨6, by decide⟩ ⟨3, by decide⟩
  · exact echo_forces_three query14 ⟨6, by decide⟩ ⟨3, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

theorem complete13 : Complete nextFast compactInitial 3 query13 answers13 := by
  apply terminal_family_three_checked query13 answers13 ⟨7, by decide⟩ ⟨2, by decide⟩
  · exact echo_forces_three query13 ⟨7, by decide⟩ ⟨2, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

theorem complete12 : Complete nextFast compactInitial 3 query12 answers12 := by
  apply terminal_family_three_checked query12 answers12 ⟨8, by decide⟩ ⟨1, by decide⟩
  · exact echo_forces_three query12 ⟨8, by decide⟩ ⟨1, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

theorem complete11 : Complete nextFast compactInitial 3 query11 answers11 := by
  apply terminal_family_three_checked query11 answers11 ⟨0, by decide⟩ ⟨0, by decide⟩
  · exact echo_forces_three query11 ⟨0, by decide⟩ ⟨0, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

theorem complete9 : Complete nextFast compactInitial 3 query9 answers9 := by
  apply terminal_family_three_checked query9 answers9 ⟨3, by decide⟩ ⟨8, by decide⟩
  · exact echo_forces_three query9 ⟨3, by decide⟩ ⟨8, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

theorem complete8 : Complete nextFast compactInitial 3 query8 answers8 := by
  apply terminal_family_three_checked query8 answers8 ⟨4, by decide⟩ ⟨7, by decide⟩
  · exact echo_forces_three query8 ⟨4, by decide⟩ ⟨7, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

theorem complete7 : Complete nextFast compactInitial 3 query7 answers7 := by
  apply terminal_family_three_checked query7 answers7 ⟨5, by decide⟩ ⟨6, by decide⟩
  · exact echo_forces_three query7 ⟨5, by decide⟩ ⟨6, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

theorem complete6 : Complete nextFast compactInitial 3 query6 answers6 := by
  apply terminal_family_three_checked query6 answers6 ⟨6, by decide⟩ ⟨5, by decide⟩
  · exact echo_forces_three query6 ⟨6, by decide⟩ ⟨5, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

theorem complete5 : Complete nextFast compactInitial 3 query5 answers5 := by
  apply terminal_family_three_checked query5 answers5 ⟨7, by decide⟩ ⟨4, by decide⟩
  · exact echo_forces_three query5 ⟨7, by decide⟩ ⟨4, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

theorem complete4 : Complete nextFast compactInitial 3 query4 answers4 := by
  apply terminal_family_three_checked query4 answers4 ⟨8, by decide⟩ ⟨3, by decide⟩
  · exact echo_forces_three query4 ⟨8, by decide⟩ ⟨3, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

theorem complete3 : Complete nextFast compactInitial 3 query3 answers3 := by
  apply terminal_family_three_checked query3 answers3 ⟨0, by decide⟩ ⟨2, by decide⟩
  · exact echo_forces_three query3 ⟨0, by decide⟩ ⟨2, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

#print axioms P196.OriginalCountObserver.FirstHit89FibreCertificate.complete51
#print axioms P196.OriginalCountObserver.FirstHit89FibreCertificate.complete50
#print axioms P196.OriginalCountObserver.FirstHit89FibreCertificate.complete48
#print axioms P196.OriginalCountObserver.FirstHit89FibreCertificate.complete47
#print axioms P196.OriginalCountObserver.FirstHit89FibreCertificate.complete46
#print axioms P196.OriginalCountObserver.FirstHit89FibreCertificate.complete44
#print axioms P196.OriginalCountObserver.FirstHit89FibreCertificate.complete43
#print axioms P196.OriginalCountObserver.FirstHit89FibreCertificate.complete42
#print axioms P196.OriginalCountObserver.FirstHit89FibreCertificate.complete41
#print axioms P196.OriginalCountObserver.FirstHit89FibreCertificate.complete39
#print axioms P196.OriginalCountObserver.FirstHit89FibreCertificate.complete38
#print axioms P196.OriginalCountObserver.FirstHit89FibreCertificate.complete37
#print axioms P196.OriginalCountObserver.FirstHit89FibreCertificate.complete36
#print axioms P196.OriginalCountObserver.FirstHit89FibreCertificate.complete35
#print axioms P196.OriginalCountObserver.FirstHit89FibreCertificate.complete33
#print axioms P196.OriginalCountObserver.FirstHit89FibreCertificate.complete32
#print axioms P196.OriginalCountObserver.FirstHit89FibreCertificate.complete31
#print axioms P196.OriginalCountObserver.FirstHit89FibreCertificate.complete30
#print axioms P196.OriginalCountObserver.FirstHit89FibreCertificate.complete29
#print axioms P196.OriginalCountObserver.FirstHit89FibreCertificate.complete28
#print axioms P196.OriginalCountObserver.FirstHit89FibreCertificate.complete26
#print axioms P196.OriginalCountObserver.FirstHit89FibreCertificate.complete25
#print axioms P196.OriginalCountObserver.FirstHit89FibreCertificate.complete24
#print axioms P196.OriginalCountObserver.FirstHit89FibreCertificate.complete23
#print axioms P196.OriginalCountObserver.FirstHit89FibreCertificate.complete22
#print axioms P196.OriginalCountObserver.FirstHit89FibreCertificate.complete21
#print axioms P196.OriginalCountObserver.FirstHit89FibreCertificate.complete20
#print axioms P196.OriginalCountObserver.FirstHit89FibreCertificate.complete18
#print axioms P196.OriginalCountObserver.FirstHit89FibreCertificate.complete17
#print axioms P196.OriginalCountObserver.FirstHit89FibreCertificate.complete16
#print axioms P196.OriginalCountObserver.FirstHit89FibreCertificate.complete15
#print axioms P196.OriginalCountObserver.FirstHit89FibreCertificate.complete14
#print axioms P196.OriginalCountObserver.FirstHit89FibreCertificate.complete13
#print axioms P196.OriginalCountObserver.FirstHit89FibreCertificate.complete12
#print axioms P196.OriginalCountObserver.FirstHit89FibreCertificate.complete11
#print axioms P196.OriginalCountObserver.FirstHit89FibreCertificate.complete9
#print axioms P196.OriginalCountObserver.FirstHit89FibreCertificate.complete8
#print axioms P196.OriginalCountObserver.FirstHit89FibreCertificate.complete7
#print axioms P196.OriginalCountObserver.FirstHit89FibreCertificate.complete6
#print axioms P196.OriginalCountObserver.FirstHit89FibreCertificate.complete5
#print axioms P196.OriginalCountObserver.FirstHit89FibreCertificate.complete4
#print axioms P196.OriginalCountObserver.FirstHit89FibreCertificate.complete3

end P196.OriginalCountObserver.FirstHit89FibreCertificate
