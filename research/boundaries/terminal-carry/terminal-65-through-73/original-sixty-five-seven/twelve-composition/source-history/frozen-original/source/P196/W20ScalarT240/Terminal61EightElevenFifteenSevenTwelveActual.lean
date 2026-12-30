import Lean
import P196.W20ScalarT240.Terminal61EightElevenFifteenThreeElevenRefinedActual
import P196.W20ScalarT240.Terminal61EightElevenFifteenEightIncomingActual
import P196.W20ScalarT240.Terminal73TwelveFourClosedActual

namespace W20ScalarT240.Terminal61EightElevenFifteenSevenTwelve
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat := rows.getD (base+s) []
abbrev H (rows : List (List Nat)) (base s i : Nat) : Nat :=
  highCarryAt (Q rows base s) (scalarCarry (base+s)) i

private abbrev take_value := p196ThirteenSevenLateValue

def Origins (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop :=
  (∃ e f g h : Fin 2,
    Terminal61EightElevenFifteenThreeElevenRefined.ActualProfile width rows base e f g h) ∨
  (∃ p : Fin 7, ∃ a b c d : Fin 2,
    Terminal61EightElevenFifteenEightIncoming.ActualProfile width rows base p a b c d)

def Final69 (rows : List (List Nat)) (base : Nat) : Prop :=
  ((Q rows base 69).getD 4 0=0 ∧ H rows base 69 5=1 ∧ H rows base 71 5=1) ∨
  ((Q rows base 69).getD 4 0=3 ∧ H rows base 69 5=0 ∧ H rows base 71 5=0)

def ThreeReturn (rows : List (List Nat)) (base : Nat) : Prop :=
  (Q rows base 65).take 6=[5,13,7,3,11,10] ∧
  (Q rows base 66).take 6=[11,6,15,7,3,2] ∧
  (Q rows base 67).take 6=[11,8,12,13,10,5] ∧
  (Q rows base 68).take 6=[3,18,5,8,1,11] ∧
  (Q rows base 69).take 5=[12,14,13,9,3] ∧
  H rows base 65 6=1 ∧ H rows base 67 6=0 ∧ H rows base 69 5=0

theorem profile_three_next
    (width : Nat) (rows : List (List Nat)) (base : Nat)
    (e f g h : Fin 2)
    (prior : Terminal61EightElevenFifteenThreeElevenRefined.ActualProfile
      width rows base e f g h)
    (final69 : Final69 rows base) : ThreeReturn rows base := by
  have fifth69 : (Q rows base 69).getD 4 0=2+e.val :=
    take_value _ _ 5 4 (by decide) prior.q69
  have eOne : e.val=1 := by
    rcases final69 with zero | three
    · omega
    · omega
  have gZero : g.val=0 := by
    have relation := prior.cut_relation
    omega
  have q66 : (Q rows base 66).take 6=[11,6,15,7,3,2] := by
    simpa only [eOne] using prior.q66
  have q67 : (Q rows base 67).take 6=[11,8,12,13,10,5] := by
    simpa only [eOne] using prior.q67
  have q68 : (Q rows base 68).take 6=[3,18,5,8,1,11] := by
    simpa only [eOne] using prior.q68
  have q69 : (Q rows base 69).take 5=[12,14,13,9,3] := by
    simpa only [eOne] using prior.q69
  exact ⟨prior.q65,q66,q67,q68,q69,prior.ecut.symm.trans eOne,
    prior.gcut.symm.trans gZero,prior.cut69_five⟩

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Terminal61EightElevenFifteenSevenRefined.ActualProfile width rows base
  origins : Origins width rows base
  late69 : ∃ v : Fin 10, ∃ a b c d : Fin 2,
    Terminal69FourteenThirteenNineNext.ActualProfile width rows base v a b c d
  late73 : Terminal73TwelveFourClosed.ActualProfile width rows base
  q69 : (Q rows base 69).take 4=[12,14,13,9]
  q73 : (Q rows base 73).take 4=[11,12,12,8]
  cut73_four : H rows base 73 4=1
  fifth65_values : (Q rows base 65).getD 4 0∈[3,6,8,11]
  fifth69_port : Final69 rows base
  three_return : (Q rows base 65).take 4=[5,13,7,3] → ThreeReturn rows base


theorem profile_common
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (prior : Terminal61EightElevenFifteenSevenRefined.ActualProfile width rows base) :
    ActualProfile width rows base := by
  have origins : Origins width rows base := by
    rcases prior.selected.1 with three | eight
    · have fifth :=
        Terminal61EightElevenFifteenThreeElevenRefined.profile_fifth_eleven
          width rows hc base hb prior three.1
      exact Or.inl
        (Terminal61EightElevenFifteenThreeElevenRefined.profile_next_column
          width rows hc base hb fifth)
    · exact Or.inr
        (Terminal61EightElevenFifteenEightIncoming.profile_fifths
          width rows hc base hb prior eight.1)
  have data : (Q rows base 69).take 4=[12,14,13,9] ∧
      (∃ v : Fin 10, ∃ a b c d : Fin 2,
        Terminal69FourteenThirteenNineNext.ActualProfile width rows base v a b c d) ∧
      (Q rows base 65).getD 4 0∈[3,6,8,11] := by
    rcases origins with three | eight
    · obtain ⟨e,f,g,h,p⟩ := three
      have q69 : (Q rows base 69).take 4=[12,14,13,9] := by
        simpa only [List.take_take] using congrArg (List.take 4) p.q69
      have fifth65 : (Q rows base 65).getD 4 0=11 :=
        take_value _ _ 6 4 (by decide) p.q65
      exact ⟨q69,p.late69,by
        simpa only [fifth65] using (show (11 : Nat)∈[3,6,8,11] by decide)⟩
    · obtain ⟨p,a,b,c,d,old⟩ := eight
      have choices : 3+p.val=3 ∨ 3+p.val=6 ∨ 3+p.val=8 := by
        rcases old.selected with three | six | eight
        · exact Or.inl three.1
        · exact Or.inr (Or.inl six.1)
        · exact Or.inr (Or.inr eight.1)
      have values : (Q rows base 65).getD 4 0∈[3,6,8,11] := by
        simp only [List.mem_cons,List.not_mem_nil,or_false]
        have pval := old.pval
        omega
      exact ⟨old.q69,old.late69,values⟩
  obtain ⟨v,a,b,c,d,late69⟩ := data.2.1
  have late73 := Terminal73TwelveFourClosed.caps_phase73_twelve_eight_profile
    width rows hc base hb late69.prior.q73three
  have eight73 : (Q rows base 73).getD 3 0=8 :=
    take_value _ _ 4 3 (by decide) late73.q73
  have final69 : Final69 rows base := by
    have selected := late69.selected
    change
      (v.val=0 ∧ a.val=1 ∧ c.val=1 ∧ (Q rows base 73).getD 3 0=8) ∨
      (v.val=2 ∧ a.val=0 ∧ c.val=0 ∧ d.val=1 ∧ (Q rows base 73).getD 3 0=4) ∨
      (v.val=3 ∧ a.val=0 ∧ c.val=0 ∧ (Q rows base 73).getD 3 0=8)
      at selected
    rcases selected with zero | two | three
    · exact Or.inl ⟨late69.prior.prior.vval.symm.trans zero.1,
        late69.prior.prior.acut.symm.trans zero.2.1,
        late69.prior.prior.ccut.symm.trans zero.2.2.1⟩
    · have four73 := two.2.2.2.2
      omega
    · exact Or.inr ⟨late69.prior.prior.vval.symm.trans three.1,
        late69.prior.prior.acut.symm.trans three.2.1,
        late69.prior.prior.ccut.symm.trans three.2.2.1⟩
  have threeReturn : (Q rows base 65).take 4=[5,13,7,3] →
      ThreeReturn rows base := by
    intro entry
    rcases origins with three | eight
    · obtain ⟨e,f,g,h,old⟩ := three
      exact profile_three_next width rows base e f g h old final69
    · obtain ⟨p,A,B,C,D,old⟩ := eight
      have incompatible : (Q rows base 65).take 4=[5,13,7,8] := by
        simpa only [List.take_take] using congrArg (List.take 4) old.q65
      have impossible := entry.symm.trans incompatible
      simp at impossible
  exact {
    prior := prior
    origins := origins
    late69 := ⟨v,a,b,c,d,late69⟩
    late73 := late73
    q69 := data.1
    q73 := late73.q73
    cut73_four := late73.cut73_four
    fifth65_values := data.2.2
    fifth69_port := final69
    three_return := threeReturn }

theorem caps_phase57_thirteen_eleven_seven_twelve_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hthirteen : (Q rows base 57).getD 3 0=13)
    (heleven : (Q rows base 61).getD 2 0=11)
    (hseven : (Q rows base 65).getD 2 0=7) :
    ActualProfile width rows base := by
  have prior :=
    Terminal61EightElevenFifteenSevenRefined.caps_phase57_thirteen_eleven_seven_refined_profile
      width rows hc base hb hfive hthirteen heleven hseven
  exact profile_common width rows hc base hb prior

theorem caps_phase57_thirteen_eleven_three_return
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hthirteen : (Q rows base 57).getD 3 0=13)
    (heleven : (Q rows base 61).getD 2 0=11)
    (entry65 : (Q rows base 65).take 4=[5,13,7,3]) :
    ∃ profile : ActualProfile width rows base, ThreeReturn rows base := by
  have hseven : (Q rows base 65).getD 2 0=7 :=
    take_value _ _ 4 2 (by decide) entry65
  have profile := caps_phase57_thirteen_eleven_seven_twelve_profile
    width rows hc base hb hfive hthirteen heleven hseven
  exact ⟨profile,profile.three_return entry65⟩

#print axioms profile_three_next
#print axioms profile_common
#print axioms caps_phase57_thirteen_eleven_seven_twelve_profile
#print axioms caps_phase57_thirteen_eleven_three_return
end W20ScalarT240.Terminal61EightElevenFifteenSevenTwelve
