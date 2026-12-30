import Lean
import P196.W20ScalarT240.Terminal65ThirteenSevenLateActual
import P196.W20ScalarT240.Terminal61EightElevenFifteenRefinedActual

namespace W20ScalarT240.Terminal61EightElevenFifteenSevenLate
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat := rows.getD (base+s) []
abbrev H (rows : List (List Nat)) (base s i : Nat) : Nat :=
  highCarryAt (Q rows base s) (scalarCarry (base+s)) i

elab "p196ElevenFifteenSevenLateEdge" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61SixFourFourthActual
    `W20ScalarT240.Terminal61SixFourFourth.actual_edge)
private abbrev actual_edge := p196ElevenFifteenSevenLateEdge
elab "p196ElevenFifteenSevenLatePhase" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal69ThirdActual
    `W20ScalarT240.Terminal69Third.phase_lt)
private abbrev phase_lt := p196ElevenFifteenSevenLatePhase
elab "p196ElevenFifteenSevenLateValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61SixFourFourthActual
    `W20ScalarT240.Terminal61SixFourFourth.take_value)
private abbrev take_value := p196ElevenFifteenSevenLateValue
elab "p196ElevenFifteenSevenLateTakeSucc" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61SixFourFourthActual
    `W20ScalarT240.Terminal61SixFourFourth.take_succ_getD)
private abbrev take_succ_getD := p196ElevenFifteenSevenLateTakeSucc
elab "p196ElevenFifteenSevenLateCut" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61SixFourFourthActual
    `W20ScalarT240.Terminal61SixFourFourth.actual_cut)
private abbrev actual_cut := p196ElevenFifteenSevenLateCut

private theorem fourth_row (q : List Nat) (w : Nat)
    (hi : 3<q.length) (entry : q.take 3=[5,13,7])
    (value : q.getD 3 0=w) : q.take 4=[5,13,7,w] := by
  have result := take_succ_getD q 3 hi
  rw [entry,value] at result
  exact result

theorem moving64_fifth (u k : Nat) (zero : (u+k)/10=0) :
    ((step 64 [15,9,3,13,9,u] k).take 5).getD 4 0=(u+1)%10+9 := by
  change (u+1)%10+(9+(u+k)/10)%10=(u+1)%10+9
  simp only [zero,Nat.add_zero]

structure ThreeIncomingProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (u : Fin 19) (k : Fin 2) : Prop where
  width_six : 6≤width
  q64five : (Q rows base 64).take 5=[15,9,3,13,9]
  cut64_five : H rows base 64 5=0
  uval : u.val=(Q rows base 64).getD 5 0
  kcut : k.val=H rows base 64 6
  q64six : (Q rows base 64).take 6=[15,9,3,13,9,u.val]
  cut64_link : (u.val+k.val)/10=0
  upper64 : u.val≤9
  q65five : (Q rows base 65).take 5=
    (step 64 [15,9,3,13,9,u.val] k.val).take 5
  fifth65_image : (Q rows base 65).getD 4 0=(u.val+1)%10+9
  fifth65_lower : 9≤(Q rows base 65).getD 4 0

theorem profile_three_incoming
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (x : Fin 19) (a b c d e : Fin 2)
    (prior : Terminal61EightElevenFifteenRefined.ActualProfile
      width rows base x a b c d e)
    (entry65 : (Q rows base 65).take 4=[5,13,7,3]) :
    ∃ u : Fin 19, ∃ k : Fin 2, ThreeIncomingProfile width rows base u k := by
  have model65 : Terminal61EightElevenFifteen.row65 x.val a b c d=[5,13,7,3] :=
    prior.prior.q65.symm.trans entry65
  have selected := Terminal61EightElevenFifteenRefined.seven_three_conditions
    x.val a b c d e prior.prior.selected model65
  have entry64 : (Q rows base 64).take 5=[15,9,3,13,9] :=
    prior.prior.q64.trans selected.2.2
  have cut64 : H rows base 64 5=0 := prior.prior.dcut.symm.trans selected.2.1
  have hw6 := prior.prior.width_six
  have ports64 := edge_ports width (base+64) _ _
    (actual_edge width rows hc _ (phase_lt base 64 hb (by decide)))
  have i64 : 5<(Q rows base 64).length := by
    rw [ports64.1]
    exact Nat.lt_of_lt_of_le (by decide : 5<6) hw6
  let u0 := (Q rows base 64).getD 5 0
  have wide64 : (Q rows base 64).take 6=[15,9,3,13,9,u0] := by
    have result := take_succ_getD (Q rows base 64) 5 i64
    rw [entry64] at result
    exact result
  have ub : u0≤18 := ports64.2.2.1 u0
    (List.mem_of_mem_take (by rw [wide64]; simp))
  let u : Fin 19 := ⟨u0,Nat.lt_succ_of_le ub⟩
  have q64 : (Q rows base 64).take 6=[15,9,3,13,9,u.val] := wide64
  obtain ⟨k,kcut,out64⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 64 (by decide) (by decide)
    6 (by decide) hw6 5 (by decide)
  have source : H rows base 64 5=(u.val+k.val)/10 :=
    actual_cut width rows hc (base+64) (phase_lt base 64 hb (by decide))
      5 hw6 _ q64 k kcut
  have zero : (u.val+k.val)/10=0 := source.symm.trans cut64
  have upper : u.val≤9 := by omega
  have image65 : (Q rows base 65).take 5=
      (step 64 [15,9,3,13,9,u.val] k.val).take 5 := by
    simpa only [q64] using out64
  have value65 := take_value _ _ 5 4 (by decide) image65
  have fifth65 : (Q rows base 65).getD 4 0=(u.val+1)%10+9 :=
    value65.trans (moving64_fifth u.val k.val zero)
  exact ⟨u,k,{
    width_six := hw6
    q64five := entry64
    cut64_five := cut64
    uval := rfl
    kcut := kcut
    q64six := q64
    cut64_link := zero
    upper64 := upper
    q65five := image65
    fifth65_image := fifth65
    fifth65_lower := by rw [fifth65]; omega }⟩

def Output (rows : List (List Nat)) (base : Nat) : Prop :=
  ((Q rows base 65).take 4=[5,13,7,7] ∧ H rows base 65 4=1 ∧
    (Q rows base 69).take 4=[12,14,11,6] ∧
    (Q rows base 73).getD 2 0∈[13,14,15,16]) ∨
  ((((Q rows base 65).take 4=[5,13,7,3] ∧ H rows base 65 4=1) ∨
      ((Q rows base 65).take 4=[5,13,7,8] ∧ H rows base 65 4=0)) ∧
    (((Q rows base 69).take 4=[12,14,13,8] ∧ H rows base 69 4=1) ∨
      ((Q rows base 69).take 4=[12,14,13,9] ∧ H rows base 69 4=0)) ∧
    (Q rows base 73).getD 2 0∈[11,12,13,14])

structure OriginalProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : ∃ x : Fin 19, ∃ a b c d e : Fin 2,
    Terminal61EightElevenFifteenRefined.ActualProfile width rows base x a b c d e
  entry65 : (Q rows base 65).take 3=[5,13,7]
  future65 : ∃ m : Fin 2, ∃ p : Fin 19, ∃ A B C D : Fin 2, ∃ y : Fin 19,
    Terminal65ThirteenSevenLate.LateProfile width rows base m p A B C D y
  selected : Output rows base
  three_incoming : (Q rows base 65).take 4=[5,13,7,3] →
    ∃ u : Fin 19, ∃ k : Fin 2, ThreeIncomingProfile width rows base u k

theorem profile_seven_late
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (x : Fin 19) (a b c d e : Fin 2)
    (prior : Terminal61EightElevenFifteenRefined.ActualProfile
      width rows base x a b c d e)
    (hseven : (Q rows base 65).getD 2 0=7) :
    OriginalProfile width rows base := by
  have entry65 : (Q rows base 65).take 3=[5,13,7] := by
    have result := prior.prior.later65.entry
    rw [hseven] at result
    exact result
  obtain ⟨m,p,A,B,C,D,y,future⟩ :=
    Terminal65ThirteenSevenLate.caps_phase65_thirteen_seven_late_profile
      width rows hc base hb entry65
  obtain ⟨E,F,G,J,late69⟩ := future.late69
  have ports65 := edge_ports width (base+65) _ _
    (actual_edge width rows hc _ (phase_lt base 65 hb (by decide)))
  have i65 : 3<(Q rows base 65).length := by
    rw [ports65.1]
    exact Nat.lt_of_lt_of_le (by decide : 3<5) future.prior.width_five
  have selected : Output rows base := by
    have source := future.prior.source_case
    unfold Terminal65ThirteenSevenLate.SourceCase at source
    have late := late69.selected
    unfold Terminal65SeventeenTwoThreeFuture.FinalPort at late
    rcases late with ⟨hm,hy,hz⟩ | ⟨hm,choices,hz⟩
    · have first :
          ((Q rows base 65).getD 3 0=3 ∧ H rows base 65 4=0) ∨
          ((Q rows base 65).getD 3 0=7 ∧ H rows base 65 4=1) := by
        rcases source with ⟨_,good⟩ | ⟨bad,_⟩
        · exact good
        · omega
      rcases first with bad | good
      · have q65 := fourth_row (Q rows base 65) 3 i65 entry65 bad.1
        have model65 : Terminal61EightElevenFifteen.row65 x.val a b c d=
            [5,13,7,3] := prior.prior.q65.symm.trans q65
        have one : H rows base 65 4=1 :=
          prior.prior.ecut.symm.trans (prior.refined.2.2 model65)
        have zero := bad.2
        omega
      · have q65 := fourth_row (Q rows base 65) 7 i65 entry65 good.1
        have q69 : (Q rows base 69).take 4=[12,14,11,6] := by
          simpa only [hm,hy] using late69.q69
        exact Or.inl ⟨q65,good.2,q69,hz⟩
    · have second :
          ((Q rows base 65).getD 3 0=3 ∧ H rows base 65 4=1) ∨
          ((Q rows base 65).getD 3 0=8 ∧ H rows base 65 4=0) := by
        rcases source with ⟨bad,_⟩ | ⟨_,good⟩
        · omega
        · exact good
      have source65 :
          ((Q rows base 65).take 4=[5,13,7,3] ∧ H rows base 65 4=1) ∨
          ((Q rows base 65).take 4=[5,13,7,8] ∧ H rows base 65 4=0) := by
        rcases second with h | h
        · exact Or.inl ⟨fourth_row _ 3 i65 entry65 h.1,h.2⟩
        · exact Or.inr ⟨fourth_row _ 8 i65 entry65 h.1,h.2⟩
      refine Or.inr ⟨source65,?_,hz⟩
      rcases choices with ⟨hy,ha⟩ | ⟨hy,ha⟩
      · have q69 : (Q rows base 69).take 4=[12,14,13,8] := by
          simpa only [hm,hy] using late69.q69
        exact Or.inl ⟨q69,late69.acut.symm.trans ha⟩
      · have q69 : (Q rows base 69).take 4=[12,14,13,9] := by
          simpa only [hm,hy] using late69.q69
        exact Or.inr ⟨q69,late69.acut.symm.trans ha⟩
  exact {
    prior := ⟨x,a,b,c,d,e,prior⟩
    entry65 := entry65
    future65 := ⟨m,p,A,B,C,D,y,future⟩
    selected := selected
    three_incoming := fun entry =>
      profile_three_incoming width rows hc base hb x a b c d e prior entry }

theorem caps_phase57_thirteen_eleven_seven_late_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hthirteen : (Q rows base 57).getD 3 0=13)
    (heleven : (Q rows base 61).getD 2 0=11)
    (hseven : (Q rows base 65).getD 2 0=7) :
    OriginalProfile width rows base := by
  obtain ⟨x,a,b,c,d,e,prior⟩ :=
    Terminal61EightElevenFifteenRefined.caps_phase57_thirteen_eleven_refined_profile
      width rows hc base hb hfive hthirteen heleven
  exact profile_seven_late width rows hc base hb x a b c d e prior hseven

theorem caps_phase57_thirteen_eleven_seven_futures
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hthirteen : (Q rows base 57).getD 3 0=13)
    (heleven : (Q rows base 61).getD 2 0=11)
    (hseven : (Q rows base 65).getD 2 0=7) :
    Output rows base :=
  (caps_phase57_thirteen_eleven_seven_late_profile
    width rows hc base hb hfive hthirteen heleven hseven).selected

theorem caps_phase57_thirteen_eleven_seven_three_fifth_lower
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hthirteen : (Q rows base 57).getD 3 0=13)
    (heleven : (Q rows base 61).getD 2 0=11)
    (entry65 : (Q rows base 65).take 4=[5,13,7,3]) :
    9≤(Q rows base 65).getD 4 0 := by
  obtain ⟨x,a,b,c,d,e,prior⟩ :=
    Terminal61EightElevenFifteenRefined.caps_phase57_thirteen_eleven_refined_profile
      width rows hc base hb hfive hthirteen heleven
  obtain ⟨u,k,p⟩ := profile_three_incoming
    width rows hc base hb x a b c d e prior entry65
  exact p.fifth65_lower

#print axioms moving64_fifth
#print axioms profile_three_incoming
#print axioms profile_seven_late
#print axioms caps_phase57_thirteen_eleven_seven_late_profile
#print axioms caps_phase57_thirteen_eleven_seven_futures
#print axioms caps_phase57_thirteen_eleven_seven_three_fifth_lower
end W20ScalarT240.Terminal61EightElevenFifteenSevenLate
