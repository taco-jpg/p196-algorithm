import P196.W20ScalarT240.Terminal61EightElevenFifteenSevenClosedActual
import P196.W20ScalarT240.Terminal61EightElevenFifteenSevenTwelveClosedActual

namespace W20ScalarT240.Terminal61EightElevenFifteenEight
open ColumnNormalization Terminal76Boundary Terminal61EightElevenFifteen
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private abbrev take_value := p196ElevenFifteenValue

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (b c d e : Fin 2) : Prop where
  prior : Terminal61EightElevenFifteenRefined.ActualProfile
    width rows base (8 : Fin 19) (0 : Fin 2) b c d e
  q61 : (Q rows base 61).take 5=[7,8,11,15,8]
  cut61_five : H rows base 61 5=0
  exits :
    (c.val=0 ∧ (Q rows base 64).take 5=[15,9,3,12,0] ∧
      (Q rows base 65).take 4=[5,13,6,3]) ∨
    (c.val=1 ∧ e.val=0 ∧ (Q rows base 64).take 5=[15,9,3,12,1] ∧
      (Q rows base 65).take 4=[5,13,6,4])

theorem caps_phase57_thirteen_eleven_eight_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hthirteen : (Q rows base 57).getD 3 0=13)
    (heleven : (Q rows base 61).getD 2 0=11) :
    ∃ b c d e : Fin 2, ActualProfile width rows base b c d e := by
  obtain ⟨x,a,b,c,d,e,prior⟩ :=
    Terminal61EightElevenFifteenRefined.caps_phase57_thirteen_eleven_refined_profile
      width rows hc base hb hfive hthirteen heleven
  have notSeven : (row65 x.val a b c d).getD 2 0=7 → False := by
    intro target
    have actual65 : (Q rows base 65).getD 2 0=7 :=
      (take_value _ _ 4 2 (by decide) prior.prior.q65).trans target
    exact Terminal61EightElevenFifteenSevenTwelveClosed.caps_phase57_thirteen_eleven_seven_excluded
      width rows hc base hb hfive hthirteen heleven actual65
  have xEight : x.val=8 := by
    have selected := prior.prior.selected
    unfold Result at selected
    rcases selected with h | h | h | h | h | h
    · exact False.elim
        (Terminal61EightElevenFifteenSevenClosed.profile_excluded
          width rows hc base hb x a b c d e prior h.1)
    · exact h.1
    · exact h.1
    · exact False.elim (notSeven (congrArg (fun q : List Nat => q.getD 2 0) h.2.2.2.2))
    · rcases h.2 with low | high
      · exact False.elim (notSeven (congrArg (fun q : List Nat => q.getD 2 0) low.2.2.2))
      · exact False.elim (notSeven (congrArg (fun q : List Nat => q.getD 2 0) high.2.2.2))
    · exact False.elim (notSeven (congrArg (fun q : List Nat => q.getD 2 0) h.2.2.2.2.2))
  have projected : a.val=0 ∧
      ((c.val=0 ∧ (Q rows base 64).take 5=[15,9,3,12,0] ∧
          (Q rows base 65).take 4=[5,13,6,3]) ∨
       (c.val=1 ∧ e.val=0 ∧ (Q rows base 64).take 5=[15,9,3,12,1] ∧
          (Q rows base 65).take 4=[5,13,6,4])) := by
    have selected := prior.prior.selected
    unfold Result at selected
    rcases selected with h | h | h | h | h | h
    · omega
    · exact ⟨h.2.1,Or.inl ⟨h.2.2.1,
        prior.prior.q64.trans h.2.2.2.1,prior.prior.q65.trans h.2.2.2.2⟩⟩
    · exact ⟨h.2.1,Or.inr ⟨h.2.2.1,h.2.2.2.1,
        prior.prior.q64.trans h.2.2.2.2.1,prior.prior.q65.trans h.2.2.2.2.2⟩⟩
    · omega
    · omega
    · omega
  have xFixed : x=(8 : Fin 19) := Fin.ext xEight
  have aFixed : a=(0 : Fin 2) := Fin.ext projected.1
  subst x
  subst a
  refine ⟨b,c,d,e,{prior := prior,q61 := prior.prior.q61,
    cut61_five := ?_,exits := projected.2}⟩
  exact prior.prior.acut.symm

theorem caps_phase57_thirteen_eleven_entry61
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hthirteen : (Q rows base 57).getD 3 0=13)
    (heleven : (Q rows base 61).getD 2 0=11) :
    (Q rows base 61).take 5=[7,8,11,15,8] := by
  obtain ⟨b,c,d,e,p⟩ := caps_phase57_thirteen_eleven_eight_profile
    width rows hc base hb hfive hthirteen heleven
  exact p.q61

theorem caps_phase57_thirteen_eleven_entries65
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hthirteen : (Q rows base 57).getD 3 0=13)
    (heleven : (Q rows base 61).getD 2 0=11) :
    (Q rows base 65).take 4=[5,13,6,3] ∨
      (Q rows base 65).take 4=[5,13,6,4] := by
  obtain ⟨b,c,d,e,p⟩ := caps_phase57_thirteen_eleven_eight_profile
    width rows hc base hb hfive hthirteen heleven
  rcases p.exits with h | h
  · exact Or.inl h.2.2
  · exact Or.inr h.2.2.2

#print axioms caps_phase57_thirteen_eleven_eight_profile
#print axioms caps_phase57_thirteen_eleven_entry61
#print axioms caps_phase57_thirteen_eleven_entries65
end W20ScalarT240.Terminal61EightElevenFifteenEight
