import P196.W20ScalarT240.Terminal22Selected16Forced24Code0Head25Cover
import P196.W20ScalarT240.Terminal22Selected16FreshHead25Excluded
import P196.W20ScalarT240.Terminal22Selected16FreshPhase24Reduced

namespace W20ScalarT240.Terminal22Selected16Forced24Code0Reduced
open ExceptionalPrefix JointChargeSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def remainingHeads25 : List (List Nat) := [[8,12,10,5,11,10,9,13,15,11,5,9],[8,12,10,5,11,10,9,13,15,11,5,10],[8,12,10,5,11,10,9,13,16,11,11,9],[8,12,10,5,11,10,9,13,16,11,11,10],[8,12,10,5,11,10,9,13,16,11,11,11],[8,12,10,5,11,10,9,13,16,11,11,12],[8,12,10,5,11,10,9,13,16,11,11,13],[8,12,10,5,11,10,9,13,16,11,11,14],[8,12,10,5,11,10,9,13,16,11,11,15],[8,12,10,5,11,10,9,13,16,11,11,16],[8,12,10,5,11,10,9,13,16,11,11,17],[8,12,10,5,11,10,9,13,16,11,11,18]]

theorem remaining_count : remainingHeads25.length=12 := by decide

theorem head_partition :
    Terminal22Selected16Forced24Code0Head25.heads25.all
      (fun q => decide (q=Terminal22Selected16FreshHead25Through27.head25 ∨
        q∈remainingHeads25))=true := by decide

/-- Keep the same actual carry equation while excluding the closed head8 family. -/
theorem caps_forced24_code0_remaining_heads
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw15 : 15≤width)
    (h27 : (rows.getD (b+27) []).take 7=[14,13,6,4,6,5,2])
    (h36 : (rows.getD (b+36) []).getD 4 0=13)
    (code : Fin 8)
    (hcode : code.val=highCarry (b+22) (rows.getD (b+22) []) 12+
      2*highCarry (b+23) (rows.getD (b+23) []) 12+
      4*highCarry (b+24) (rows.getD (b+24) []) 12)
    (hremaining : code.val/4=0)
    (hsrc : (rows.getD (b+24) []).take 15∈
      Terminal22Selected16Fresh.forced24_0At) :
    (rows.getD (b+25) []).take 12∈remainingHeads25 := by
  have hp := Terminal22Selected16Forced24Code0Head25.caps_forced24_code0_head25_cover
    width rows hc b hb hw15 code hcode hremaining hsrc
  have ht := of_decide_eq_true (List.all_eq_true.mp head_partition _ hp)
  rcases ht with hclosed | hrest
  · exact False.elim (Terminal22Selected16FreshHead25Excluded.caps_head25_excluded
      width rows hc b hb hw15 h27 h36 hclosed)
  · exact hrest

/-- The original Fresh code3 entry reaches the same twelve-head cover.
No failed unrestricted provider Certificate is assumed. -/
theorem caps_code3_remaining_heads
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw15 : 15≤width)
    (h27 : (rows.getD (b+27) []).take 7=[14,13,6,4,6,5,2])
    (h36 : (rows.getD (b+36) []).getD 4 0=13)
    (code : Fin 8)
    (hcode : code.val=highCarry (b+22) (rows.getD (b+22) []) 12+
      2*highCarry (b+23) (rows.getD (b+23) []) 12+
      4*highCarry (b+24) (rows.getD (b+24) []) 12)
    (hthree : code.val=3)
    (hsrc : (rows.getD (b+22) []).take 15∈
      Terminal22Selected16Fresh.forced22_3At) :
    (rows.getD (b+25) []).take 12∈remainingHeads25 := by
  have h24 := Terminal22Selected16FreshPhase24Reduced.caps_code3_fresh24
    width rows hc b hb hw15 h27 h36 code hcode hthree hsrc
  exact caps_forced24_code0_remaining_heads width rows hc b hb hw15 h27 h36
    code hcode (by omega) h24

#print axioms remaining_count
#print axioms head_partition
#print axioms caps_forced24_code0_remaining_heads
#print axioms caps_code3_remaining_heads
end W20ScalarT240.Terminal22Selected16Forced24Code0Reduced
