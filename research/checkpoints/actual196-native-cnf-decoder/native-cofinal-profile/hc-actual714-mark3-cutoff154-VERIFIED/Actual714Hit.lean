import Actual714Numeric600
import Actual714LastChunk
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
open DecimalDigits
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
variable {J : Nat}
def actual714Number : Nat := 10317304991156016459295845181004554432640985718187853957565507496241720595168227091775148447264527628769817147875063771421469263448978457900006189982228412149322889906099987549898442530741240674694788507180778158354616448514782897317724861161436848154557604576819165901462234555100715495830646106510905037129
def actual714Digit (i : Nat) : Nat := (actual714Number / 10^i)%10
def actual714Literal : Word := ⟨[10, 2, 4, 8, 10, 3, 5, 4, 18, 9, 2, 6, 11, 6, 1, 7, 10, 10, 5, 12, 10, 14, 14, 12, 9, 6, 8, 8, 1, 1, 5, 9, 10, 9, 7, 6, 5, 8, 10, 5, 0, 18, 13, 11, 8, 10, 9, 9, 14, 14, 13, 9, 3, 15, 12, 12, 10, 10, 10, 6, 8, 11, 12, 15, 9, 6, 5, 7, 8, 3, 6, 13, 13, 7, 8, 13, 9, 5, 9, 16, 8, 11, 9, 14, 11, 6, 6, 12, 12, 8, 10, 8, 8, 10, 9, 8, 10, 12, 7, 10, 15, 14, 6, 17, 9, 8, 7, 6, 12, 15, 15, 11, 14, 6, 10, 10, 13, 7, 5, 6, 3, 5, 11, 6, 12, 7, 8, 7, 8, 12, 17, 17, 16, 12, 9, 12, 15, 18, 9, 9, 0, 6, 6, 10, 17, 17, 17, 10, 4, 5, 11, 12, 5, 3],none⟩
theorem actual714_numeric : Lychrel196.orbit 196 714=actual714Number := by
  calc
    Lychrel196.orbit 196 714 = Lychrel196.orbit (Lychrel196.orbit 196 700) 14 := orbit_add_exact 196 700 14
    _ = actual714Number := by rw [actual714_at700]; exact actual714_lastChunk
theorem actual714_digits_canonical : Canonical actual714Number actual714Digit 308 := by
  refine ⟨by decide,?_,by decide +kernel,by decide +kernel⟩
  intro i _
  have h : actual714Digit i<10 := Nat.mod_lt _ (by decide)
  omega
theorem actual714_fold : foldPrefix 308 (columnSum actual714Digit 308)=actual714Literal := by decide +kernel
theorem actual714_original_word : actualWord 714=actual714Literal := by
  have h : Canonical (Lychrel196.orbit 196 714) actual714Digit 308 := by
    rw [actual714_numeric]; exact actual714_digits_canonical
  exact (actualWord_of_canonical_iterate 714 308 actual714Digit h).trans actual714_fold
theorem actual714_signature :
    (actualWord 714).pairs.length=154 ∧
    hcProfile.run hcProfile.start (actualWord 714).pairs=h3iPred.1 ∧
    (actualWord 714).center=slotCenter h3iPred.2.val ∧
    h3Group.run h3Group.start (actualWord 714).pairs=1 := by
  rw [actual714_original_word]
  decide +kernel
/-- One genuine original actual-196 occurrence refutes this fixed
    HC+flip-on-3+parity factoring assumption when B≤154.
    NO statement about arbitrary larger cutoff or unrestricted DFA. -/
theorem no_original_hc_mark3_cutoff154 (M : DFA J) (B : Nat) (hB : B≤154)
    (hobs : TailActionRefines h3Group M B) : Closed M → Safe M → ¬ M.accepts ⟨[7],some 18⟩ := by
  intro hc hsafe hs
  have hlen : B≤(actualWord 714).pairs.length := by rw [actual714_signature.1]; exact hB
  exact h3p_pred_alt_pointwise_reject M B hc hsafe hs hobs h3iPred (Or.inl rfl)
    (actualWord 714) hlen actual714_signature.2.1 actual714_signature.2.2.1
    (actual_accepts_every M hc hs 714)
#print axioms actual714Number
#print axioms actual714Digit
#print axioms actual714Literal
#print axioms actual714_numeric
#print axioms actual714_digits_canonical
#print axioms actual714_fold
#print axioms actual714_original_word
#print axioms actual714_signature
#print axioms no_original_hc_mark3_cutoff154
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
