import Lean
import P196.W20ScalarT240.Terminal61EightElevenFifteenSevenTwelveActual
import P196.W20ScalarT240.Terminal61EightElevenFifteenEightSixNextActual
import P196.W20ScalarT240.Terminal69FourteenThirteenNineThreeClosedActual

namespace W20ScalarT240.Terminal61EightElevenFifteenSevenZero
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat := rows.getD (base+s) []
abbrev H (rows : List (List Nat)) (base s i : Nat) : Nat :=
  highCarryAt (Q rows base s) (scalarCarry (base+s)) i

private abbrev take_value := p196ThirteenSevenLateValue

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (p : Fin 7) (a b c d : Fin 2) : Prop where
  prior : Terminal61EightElevenFifteenSevenTwelve.ActualProfile width rows base
  origin : Terminal61EightElevenFifteenEightIncoming.ActualProfile
    width rows base p a b c d
  late69 : Terminal69FourteenThirteenNineThreeClosed.ZeroProfile width rows base
  selected : Terminal61EightElevenFifteenEightIncoming.ThreePort p a b c d ∨
    Terminal61EightElevenFifteenEightIncoming.EightPort p a b c d
  q65four : (Q rows base 65).take 4=[5,13,7,8]
  cut65_four : H rows base 65 4=0
  fifth65_values : (Q rows base 65).getD 4 0∈[3,8]
  port65 : ((Q rows base 65).take 5=[5,13,7,8,3] ∧ H rows base 65 5=1) ∨
    ((Q rows base 65).take 5=[5,13,7,8,8] ∧ H rows base 65 5=0)
  cut67_five : H rows base 67 5=1
  q69 : (Q rows base 69).take 5=[12,14,13,9,0]
  cut69_five : H rows base 69 5=1
  cut71_five : H rows base 71 5=1

theorem profile_refined
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (prior : Terminal61EightElevenFifteenSevenTwelve.ActualProfile width rows base) :
    ∃ p : Fin 7, ∃ a b c d : Fin 2, ActualProfile width rows base p a b c d := by
  have late69 :=
    Terminal69FourteenThirteenNineThreeClosed.caps_phase69_fourteen_thirteen_nine_zero_profile
      width rows hc base hb prior.q69
  have eightOrigin : ∃ p : Fin 7, ∃ a b c d : Fin 2,
      Terminal61EightElevenFifteenEightIncoming.ActualProfile width rows base p a b c d := by
    rcases prior.origins with three | eight
    · obtain ⟨e,f,g,h,old⟩ := three
      have entryThree : (Q rows base 65).take 4=[5,13,7,3] := by
        simpa only [List.take_take] using congrArg (List.take 4) old.q65
      rcases prior.three_return entryThree with ⟨_,_,_,_,q69three,_,_,_⟩
      have impossible := late69.q69.symm.trans q69three
      simp at impossible
    · exact eight
  obtain ⟨p,a,b,c,d,old⟩ := eightOrigin
  have selected : Terminal61EightElevenFifteenEightIncoming.ThreePort p a b c d ∨
      Terminal61EightElevenFifteenEightIncoming.EightPort p a b c d := by
    rcases old.selected with three | six | eight
    · exact Or.inl three
    · have entrySix : (Q rows base 65).take 5=[5,13,7,8,6] := by
        simpa only [six.1] using old.q65
      obtain ⟨f,h,next⟩ := Terminal61EightElevenFifteenEightSixNext.profile_six_next
        width rows hc base hb prior entrySix
      have impossible := late69.q69.symm.trans next.q69
      simp at impossible
    · exact Or.inr eight
  have q65four : (Q rows base 65).take 4=[5,13,7,8] := by
    simpa only [List.take_take] using congrArg (List.take 4) old.q65
  have cut65four : H rows base 65 4=0 := by
    rcases prior.prior.selected.1 with three | eight
    · have impossible := q65four.symm.trans three.1
      simp at impossible
    · exact eight.2
  have choices : 3+p.val=3 ∨ 3+p.val=8 := by
    rcases selected with three | eight
    · exact Or.inl three.1
    · exact Or.inr eight.1
  have values : (Q rows base 65).getD 4 0∈[3,8] := by
    rw [←old.pval]
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using choices
  have port65 :
      ((Q rows base 65).take 5=[5,13,7,8,3] ∧ H rows base 65 5=1) ∨
      ((Q rows base 65).take 5=[5,13,7,8,8] ∧ H rows base 65 5=0) := by
    rcases selected with three | eight
    · exact Or.inl ⟨by simpa only [three.1] using old.q65,
        old.acut.symm.trans three.2.1⟩
    · exact Or.inr ⟨by simpa only [eight.1] using old.q65,
        old.acut.symm.trans eight.2.1⟩
  have cut67one : H rows base 67 5=1 := by
    rcases selected with three | eight
    · exact old.ccut.symm.trans three.2.2.1
    · exact old.ccut.symm.trans eight.2.2.1
  exact ⟨p,a,b,c,d,{
    prior := prior
    origin := old
    late69 := late69
    selected := selected
    q65four := q65four
    cut65_four := cut65four
    fifth65_values := values
    port65 := port65
    cut67_five := cut67one
    q69 := late69.q69
    cut69_five := late69.cut69_five
    cut71_five := late69.cut71_five }⟩

theorem caps_phase57_thirteen_eleven_seven_zero_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hthirteen : (Q rows base 57).getD 3 0=13)
    (heleven : (Q rows base 61).getD 2 0=11)
    (hseven : (Q rows base 65).getD 2 0=7) :
    ∃ p : Fin 7, ∃ a b c d : Fin 2, ActualProfile width rows base p a b c d := by
  have prior :=
    Terminal61EightElevenFifteenSevenTwelve.caps_phase57_thirteen_eleven_seven_twelve_profile
      width rows hc base hb hfive hthirteen heleven hseven
  exact profile_refined width rows hc base hb prior

theorem caps_phase57_thirteen_eleven_three_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hthirteen : (Q rows base 57).getD 3 0=13)
    (heleven : (Q rows base 61).getD 2 0=11)
    (entry65 : (Q rows base 65).take 4=[5,13,7,3]) : False := by
  have hseven : (Q rows base 65).getD 2 0=7 :=
    take_value _ _ 4 2 (by decide) entry65
  obtain ⟨p,a,b,c,d,profile⟩ := caps_phase57_thirteen_eleven_seven_zero_profile
    width rows hc base hb hfive hthirteen heleven hseven
  have impossible := entry65.symm.trans profile.q65four
  simp at impossible

theorem caps_phase57_thirteen_eleven_eight_six_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hthirteen : (Q rows base 57).getD 3 0=13)
    (heleven : (Q rows base 61).getD 2 0=11)
    (entry65 : (Q rows base 65).take 5=[5,13,7,8,6]) : False := by
  have hseven : (Q rows base 65).getD 2 0=7 :=
    take_value _ _ 5 2 (by decide) entry65
  have fifth65 : (Q rows base 65).getD 4 0=6 :=
    take_value _ _ 5 4 (by decide) entry65
  obtain ⟨p,a,b,c,d,profile⟩ := caps_phase57_thirteen_eleven_seven_zero_profile
    width rows hc base hb hfive hthirteen heleven hseven
  have values := profile.fifth65_values
  rw [fifth65] at values
  simp at values

#print axioms profile_refined
#print axioms caps_phase57_thirteen_eleven_seven_zero_profile
#print axioms caps_phase57_thirteen_eleven_three_excluded
#print axioms caps_phase57_thirteen_eleven_eight_six_excluded
end W20ScalarT240.Terminal61EightElevenFifteenSevenZero
