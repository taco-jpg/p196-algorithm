import P196.W20ScalarT240.Terminal22Selected16Forced24HeadsPhase53Partition
import P196.W20ScalarT240.Terminal22Selected16Forced24HeadsRemainingThrough53Actual

namespace W20ScalarT240.Terminal22Selected16Forced24HeadsPhase53
open ExceptionalPrefix JointChargeSupport PrefixTreeForest
open Terminal22Selected16Phase53Providers
open Terminal22Selected16Forced24HeadsRemainingThrough53
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

theorem at53_eq_terminal53 : at53=terminal53 := by decide +kernel

theorem caps_matched53_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw6 : 6≤width)
    (hentry : (rows.getD (b+53) []).take 5∈matched53) : False := by
  exact caps_provider53_excluded width rows hc b hb hw6 (matched_provider _ hentry)

theorem caps_cover_remaining53
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw6 : 6≤width)
    (hentry : (rows.getD (b+53) []).take 5∈terminal53) :
    (rows.getD (b+53) []).take 5∈remaining53 := by
  rcases (mem_partition _).mp hentry with hm | hr
  · exact False.elim (caps_matched53_excluded width rows hc b hb hw6 hm)
  · exact hr

theorem caps_entry45_remaining53
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw15 : 15≤width)
    (h27 : (rows.getD (b+27) []).take 7=[14,13,6,4,6,5,2])
    (h36 : (rows.getD (b+36) []).getD 4 0=13)
    (hentry : (rows.getD (b+45) []).take 7∈seedRows) :
    (rows.getD (b+53) []).take 5∈remaining53 := by
  have endpoint : (rows.getD (b+53) []).take 5∈at53 :=
    caps_certificate_endpoint certificate width rows hc b hb hw15 h27 h36 hentry
  apply caps_cover_remaining53 width rows hc b hb (by omega)
  simpa only [at53_eq_terminal53] using endpoint

theorem caps_entry36_remaining53
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw15 : 15≤width)
    (h27 : (rows.getD (b+27) []).take 7=[14,13,6,4,6,5,2])
    (h36 : (rows.getD (b+36) []).getD 4 0=13)
    (hentry : (rows.getD (b+36) []).take 10∈
      Terminal22Selected16Forced24HeadsPhase36.remaining36) :
    (rows.getD (b+53) []).take 5∈remaining53 := by
  have endpoint : (rows.getD (b+53) []).take 5∈at53 :=
    caps_entry36_certificate_endpoint certificate width rows hc b hb hw15 h27 h36 hentry
  apply caps_cover_remaining53 width rows hc b hb (by omega)
  simpa only [at53_eq_terminal53] using endpoint

theorem caps_twelve_heads_remaining53
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw15 : 15≤width)
    (h27 : (rows.getD (b+27) []).take 7=[14,13,6,4,6,5,2])
    (h36 : (rows.getD (b+36) []).getD 4 0=13)
    (hentry : (rows.getD (b+25) []).take 12∈
      Terminal22Selected16Forced24HeadsThrough36.seedRows) :
    (rows.getD (b+53) []).take 5∈remaining53 := by
  have endpoint : (rows.getD (b+53) []).take 5∈at53 :=
    caps_twelve_heads_certificate_endpoint certificate width rows hc b hb hw15 h27 h36 hentry
  apply caps_cover_remaining53 width rows hc b hb (by omega)
  simpa only [at53_eq_terminal53] using endpoint

theorem caps_forced24_code0_remaining53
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
    (rows.getD (b+53) []).take 5∈remaining53 := by
  have endpoint : (rows.getD (b+53) []).take 5∈at53 :=
    caps_forced24_code0_certificate_endpoint certificate width rows hc b hb hw15 h27 h36 code hcode hremaining hsrc
  apply caps_cover_remaining53 width rows hc b hb (by omega)
  simpa only [at53_eq_terminal53] using endpoint

theorem caps_code3_remaining53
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
    (rows.getD (b+53) []).take 5∈remaining53 := by
  have endpoint : (rows.getD (b+53) []).take 5∈at53 :=
    caps_code3_certificate_endpoint certificate width rows hc b hb hw15 h27 h36 code hcode hthree hsrc
  apply caps_cover_remaining53 width rows hc b hb (by omega)
  simpa only [at53_eq_terminal53] using endpoint

#print axioms at53_eq_terminal53
#print axioms caps_matched53_excluded
#print axioms caps_cover_remaining53
#print axioms caps_entry45_remaining53
#print axioms caps_entry36_remaining53
#print axioms caps_twelve_heads_remaining53
#print axioms caps_forced24_code0_remaining53
#print axioms caps_code3_remaining53

end W20ScalarT240.Terminal22Selected16Forced24HeadsPhase53
