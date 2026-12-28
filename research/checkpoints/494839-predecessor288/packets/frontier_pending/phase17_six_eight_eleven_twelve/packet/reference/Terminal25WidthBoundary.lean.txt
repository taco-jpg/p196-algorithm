import P196.W20ScalarT240.Terminal25OtherFourthActual

namespace W20ScalarT240.Terminal25WidthBoundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem width_three_excluded (rows : List (List Nat))
    (hc : capsB 3 rows=true) : False := by
  have tail := caps_scalar_tail 3 rows hc 185 (by decide)
  change (rows.getD 185 []).getD 2 0=4 at tail
  have cover := Terminal25TripleFuture.caps_phase25_third_cover
    3 rows hc 160 (Or.inr (Or.inr rfl))
  change (rows.getD 185 []).getD 2 0=10 ∨
    (rows.getD 185 []).getD 2 0=11 ∨
    (rows.getD 185 []).getD 2 0=14 ∨
    (rows.getD 185 []).getD 2 0=15 ∨
    (rows.getD 185 []).getD 2 0=16 at cover
  rw [tail] at cover
  omega

theorem caps_width_four (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) : 4≤width := by
  have hw3 := W20ScalarT240.caps_width_three width rows hc
  by_cases hw4 : 4≤width
  · exact hw4
  · have hw : width=3 := by omega
    subst width
    exact (width_three_excluded rows hc).elim

theorem caps_phase25_third_prefix
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (rows.getD (base+25) []).take 3=
      [8,12,(rows.getD (base+25) []).getD 2 0] := by
  obtain ⟨r,a,b,c,d,u,rv,_ac,_bc,_cc,_dc,_uc,q25,_p⟩ :=
    Terminal25TripleFuture.caps_phase25_triple_profile width rows hc base hb
  simpa only [rv] using q25

theorem caps_phase25_sixteen_coefficient_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hv : (rows.getD (base+25) []).getD 2 0=16) : False := by
  have q25 := caps_phase25_third_prefix width rows hc base hb
  rw [hv] at q25
  exact Terminal25OtherFourth.caps_phase25_sixteen_excluded
    width rows hc base hb (caps_width_four width rows hc) q25

#print axioms caps_width_four
#print axioms caps_phase25_third_prefix
#print axioms caps_phase25_sixteen_coefficient_excluded
end W20ScalarT240.Terminal25WidthBoundary
