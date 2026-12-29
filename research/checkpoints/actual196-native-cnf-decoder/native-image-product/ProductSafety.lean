import ProductCheck
import ImageActual
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.ProductTest
open Agent107.FoldedTransducer Agent107.FoldedDFA FinitePrefixCertificate
open DecimalDigits FoldedDecimal Fusion196.Forward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
variable {N : Nat}
def monCode : MonitorState → Fin 4
  | .m0 => 0
  | .m1 => 1
  | .m2 => 2
  | .m3 => 3
def monDecode (i : Fin 4) : MonitorState :=
  if i.val = 0 then .m0 else if i.val = 1 then .m1 else if i.val = 2 then .m2 else .m3
theorem mon_round (m : MonitorState) : monDecode (monCode m) = m := by cases m <;> rfl
def safeMonitor : DFA 4 where
  positive := by decide
  step i q := monCode (monitorStep (monDecode i) q)
  final i c := !(badTerminal (monDecode i) c)
theorem mon_run (i : Fin 4) (xs : List Nat) :
    monDecode (safeMonitor.run i xs) = runMonitorFrom (monDecode i) xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons q qs ih =>
    rw [DFA.run_cons,ih]
    change runMonitorFrom (monDecode (monCode (monitorStep (monDecode i) q))) qs = _
    rw [mon_round]
    rfl
theorem safeMonitor_iff (L : Nat) (q : Nat → Nat) (h : Admissible L q) :
    safeMonitor.accepts (foldPrefix L q) ↔ ¬ BadWord L q := by
  unfold DFA.accepts
  change (!(badTerminal (monDecode (safeMonitor.run safeMonitor.start (foldPrefix L q).pairs))
    (foldPrefix L q).center)) = true ↔ _
  rw [mon_run]
  change (!(badTerminal (runMonitor (foldPrefix L q).pairs) (foldPrefix L q).center)) = true ↔ _
  simp only [Bool.not_eq_true']
  rw [← monitor_badWord_correspondence L q h]
  cases he : badTerminal (runMonitor (foldPrefix L q).pairs) (foldPrefix L q).center <;> simp [he,foldPrefix] at *
theorem image_admissible (M : DFA N) (w : Word) (h : (image M).accepts w) :
    ∃ L q, Admissible L q ∧ foldPrefix L q = w := by
  rcases (exact_image M w).1 h with rfl | ⟨u,hu,L,q,ha,h1,rfl⟩
  · exact ⟨3,seedCols,seedAdmissible,by decide +kernel⟩
  · exact ⟨_,_,NormalizationBridge.admissible_next q L ha,rfl⟩
theorem image_safe_iff (M : DFA N) : Safe (image M) ↔ Includes (image M) safeMonitor := by
  constructor
  · intro h w hw
    obtain ⟨L,q,ha,rfl⟩ := image_admissible M w hw
    exact (safeMonitor_iff L q ha).2 (h L q ha hw)
  · intro h L q ha hw
    exact (safeMonitor_iff L q ha).1 (h _ hw)
def checkImageSafety (M : DFA N) : Bool := checkImageInclusion M safeMonitor
theorem checkImageSafety_iff (M : DFA N) :
    checkImageSafety M = true ↔ Safe (image M) :=
  (checkImageInclusion_iff M safeMonitor).trans (image_safe_iff M).symm
def checkRepair (M : DFA N) : Bool := checkImageInclusion M M && checkImageSafety M
theorem checkRepair_iff (M : DFA N) :
    checkRepair M = true ↔ Closed M ∧ M.accepts ⟨[7],some 18⟩ ∧ Safe (image M) := by
  simp [checkRepair,checkImageInclusion_iff,image_inclusion,checkImageSafety_iff,and_assoc]
theorem checkRepair_certificate (M : DFA N) (h : checkRepair M = true) :
    HasCertificate (count N) := by
  rcases (checkRepair_iff M).1 h with ⟨hc,hs,hsi⟩
  have hi := (image_inclusion M).2 ⟨hc,hs⟩
  exact image_renewal_decodes M (image_mono hi) hsi
theorem checkRepair_decimal (M : DFA N) (h : checkRepair M = true) :
    Lychrel196.Decimal196Conjecture := by
  obtain ⟨B,r,s,hb⟩ := checkRepair_certificate M h
  exact checkBooleanCertificate196_sound B r s hb
#print axioms mon_round
#print axioms mon_run
#print axioms safeMonitor_iff
#print axioms image_admissible
#print axioms image_safe_iff
#print axioms checkImageSafety_iff
#print axioms checkRepair_iff
#print axioms checkRepair_certificate
#print axioms checkRepair_decimal
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.ProductTest
