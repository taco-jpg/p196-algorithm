import P196.W20ScalarT240.Terminal57SevenElevenEightClosedActual

namespace W20ScalarT240.Terminal53TwelveElevenFifthBounds
open Terminal56SixSixteenSixteenTwoEightIncoming
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem profile_lower
    (width : Nat) (rows : List (List Nat)) (base : Nat)
    (s t u v : Fin 19) (d : Fin 2)
    (p : Terminal57SevenElevenEightClosed.IncomingProfile width rows base s t u v d) :
    4≤(Q rows base 53).getD 4 0 := by
  by_cases hw : width=5
  · have value := (p.boundary hw).2
    omega
  · have hw5 := p.width_five
    have hw6 : 6≤width := by omega
    have image := (p.interior hw6).2
    have db : d.val≤1 := Nat.le_of_lt_succ d.isLt
    have high : 4≤(v.val+d.val)%10 := by
      rcases p.source_fifth52 with five | fourteen
      · rw [five]
        omega
      · rw [fourteen]
        omega
    rw [image]
    omega

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  incoming : ∃ s t u v : Fin 19, ∃ d : Fin 2,
    Terminal57SevenElevenEightClosed.IncomingProfile width rows base s t u v d
  source_fifth52 : (Q rows base 52).getD 4 0=5 ∨
    (Q rows base 52).getD 4 0=14
  fifth53 : 4≤(Q rows base 53).getD 4 0 ∧ (Q rows base 53).getD 4 0≤15

/-- Generic source53-eleven fiber, independent of its cut4 or later57 branch. -/
theorem caps_phase53_twelve_eleven_fifth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry53 : (Q rows base 53).take 4=[12,14,12,11]) :
    ActualProfile width rows base := by
  obtain ⟨s,t,u,v,d,p⟩ :=
    Terminal57SevenElevenEightClosed.caps_phase53_twelve_eleven_fifth_profile
      width rows hc base hb entry53
  have source : (Q rows base 52).getD 4 0=5 ∨
      (Q rows base 52).getD 4 0=14 := by
    simpa only [p.prior.prior.vval] using p.source_fifth52
  exact {
    incoming := ⟨s,t,u,v,d,p⟩
    source_fifth52 := source
    fifth53 := ⟨profile_lower width rows base s t u v d p,p.fifth53_upper⟩ }

theorem caps_phase53_twelve_eleven_source52_fifth
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry53 : (Q rows base 53).take 4=[12,14,12,11]) :
    (Q rows base 52).getD 4 0=5 ∨ (Q rows base 52).getD 4 0=14 :=
  (caps_phase53_twelve_eleven_fifth_profile width rows hc base hb entry53).source_fifth52

theorem caps_phase53_twelve_eleven_fifth_bounds
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry53 : (Q rows base 53).take 4=[12,14,12,11]) :
    4≤(Q rows base 53).getD 4 0 ∧ (Q rows base 53).getD 4 0≤15 :=
  (caps_phase53_twelve_eleven_fifth_profile width rows hc base hb entry53).fifth53

#print axioms caps_phase53_twelve_eleven_fifth_profile
#print axioms caps_phase53_twelve_eleven_source52_fifth
#print axioms caps_phase53_twelve_eleven_fifth_bounds
end W20ScalarT240.Terminal53TwelveElevenFifthBounds
