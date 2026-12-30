import Lean
import P196.W20ScalarT240.Terminal61EightElevenFifteenFifthEightIncomingAlgebra
import P196.W20ScalarT240.Terminal61EightElevenFifteenEightActual

namespace W20ScalarT240.Terminal61EightElevenFifteenFifthEightIncoming
open ColumnNormalization Terminal76Boundary Terminal61EightElevenFifteen
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private abbrev actual_edge := p196ElevenFifteenEdge
private abbrev actual_forward := p196ElevenFifteenForward
private abbrev take_value := p196ElevenFifteenValue
private abbrev take_succ_getD := p196ElevenFifteenExtend
private abbrev actual_cut := p196ElevenFifteenSevenCut

structure ColumnTrace (rows : List (List Nat)) (base : Nat)
    (eta E F G : Fin 2) : Prop where
  eta_cut : eta.val=H rows base 56 7
  E_cut : E.val=H rows base 57 6
  F_cut : F.val=H rows base 58 6
  G_cut : G.val=H rows base 59 6
  forward56 : (Q rows base 57).take 6=
    (step 56 ((Q rows base 56).take 7) eta.val).take 6
  forward57 : (Q rows base 58).take 6=
    (step 57 ((Q rows base 57).take 6) E.val).take 6
  forward58 : (Q rows base 59).take 6=
    (step 58 ((Q rows base 58).take 6) F.val).take 6
  forward59 : (Q rows base 60).take 6=
    (step 59 ((Q rows base 59).take 6) G.val).take 6
  same56 : H rows base 56 6=((Q rows base 56).getD 6 0+eta.val)/10
  same57 : H rows base 57 5=((Q rows base 57).getD 5 0+E.val)/10
  same58 : H rows base 58 5=((Q rows base 58).getD 5 0+F.val)/10
  same59 : H rows base 59 5=((Q rows base 59).getD 5 0+G.val)/10
  same60 : H rows base 60 5=((Q rows base 60).getD 5 0+H rows base 60 6)/10

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : ∃ b c d e : Fin 2,
    Terminal61EightElevenFifteenEight.ActualProfile width rows base b c d e
  middle : ∃ w x v : Fin 19, ∃ a b c d : Fin 2,
    Terminal57FiveHighMiddle.ActualProfile rows base w x v a b c d
  incoming56 : ∃ u : Fin 19, ∃ A B : Fin 2,
    Terminal57FiveThirteenIncoming.ActualProfile width rows base u A B
  incoming60 : ∃ u : Fin 19, ∃ k : Fin 2, IncomingTrace rows base u k
  trace : ∃ eta E F G : Fin 2, ColumnTrace rows base eta E F G
  width_eight : 8≤width
  q57 : (Q rows base 57).take 5=[8,9,5,13,5]
  q58 : (Q rows base 58).take 5=[16,18,11,6,11]
  q59 : (Q rows base 59).take 6=[15,16,11,8,8,5]
  q60 : (Q rows base 60).take 6=[11,14,3,17,16,10]
  cut57_five : H rows base 57 5=0
  cut59_six : H rows base 59 6=0
  cut60_five : H rows base 60 5=1
  sixth56 : (Q rows base 56).getD 5 0=2 ∨ (Q rows base 56).getD 5 0=11
  branches57 :
    ((Q rows base 57).getD 5 0=1 ∧ H rows base 57 6=1 ∧
      (Q rows base 58).getD 5 0=3 ∧ H rows base 58 5=0) ∨
    ((Q rows base 57).getD 5 0=6 ∧ H rows base 57 6=0 ∧
      (Q rows base 58).getD 5 0=12 ∧ H rows base 58 5=1)
  incoming56_seventh :
    ((Q rows base 57).getD 5 0=1 ∧ (Q rows base 56).getD 5 0=11 ∧
      H rows base 56 6=0 ∧ (Q rows base 56).getD 6 0=9 ∧ H rows base 56 7=0) ∨
    ((Q rows base 57).getD 5 0=6 ∧
      (((Q rows base 56).getD 6 0=4 ∧ H rows base 56 6=0) ∨
       ((Q rows base 56).getD 6 0=13 ∧ H rows base 56 6=1)))

theorem caps_phase57_thirteen_eleven_eight_incoming_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hthirteen : (Q rows base 57).getD 3 0=13)
    (heleven : (Q rows base 61).getD 2 0=11) :
    ActualProfile width rows base := by
  obtain ⟨b61,c63,d64,e65,old⟩ :=
    Terminal61EightElevenFifteenEight.caps_phase57_thirteen_eleven_eight_profile
      width rows hc base hb hfive hthirteen heleven
  obtain ⟨u56,A56,B57,input56⟩ := old.prior.prior.incoming13
  obtain ⟨u60,k60,input60⟩ := old.prior.prior.source60
  obtain ⟨w,x,v,a,b,c,d,middle⟩ := old.prior.prior.early.middle
  have hw6 := input56.width_six
  have hw5 : 5≤width := by omega
  have wThirteen : w=(13 : Fin 19) := Fin.ext (middle.wval.trans hthirteen)
  have vEight : v.val=8 := middle.vval.trans old.prior.prior.early.fifth59
  have lowerX : 3≤x.val := by
    rw [middle.xval]
    exact input56.fifth_bounds.1
  have rec57four := actual_cut width rows hc (base+57) (by omega) 4 hw5
    _ middle.q57 a middle.acut
  change H rows base 57 4=(x.val+a.val)/10 at rec57four
  have sourceCut : (x.val+a.val)/10=0 := rec57four.symm.trans input56.source_cut
  have raw59 := middle.q59raw
  rw [wThirteen] at raw59
  have vLink : v.val=(Terminal57FiveHighFifth.row59 13 x a b).getD 4 0 :=
    middle.vval.trans (take_value _ _ 5 4 (by decide) raw59)
  have imageEight : (Terminal57FiveHighFifth.row59 13 x a b).getD 4 0=8 :=
    vLink.symm.trans vEight
  have middleValues : (Terminal57FiveHighFifth.row59 13 x a b).getD 4 0∈[7,8,10,11,12,15] := by
    rw [imageEight]
    simp
  have pair := Terminal57FiveThirteenRefined.source_certificate
    x a b lowerX sourceCut middleValues
  rw [imageEight] at pair
  have chosen57 := source_pairs_eight x.val a.val pair
  have xFive : x=(5 : Fin 19) := Fin.ext chosen57.1
  have aZero : a=(0 : Fin 2) := Fin.ext chosen57.2
  have q57five : (Q rows base 57).take 5=[8,9,5,13,5] := by
    simpa only [wThirteen,xFive] using middle.q57
  have q58five : (Q rows base 58).take 5=[16,18,11,6,11] := by
    have q := middle.q58
    rw [wThirteen,xFive,aZero] at q
    exact q.trans row58_five
  have q59five : (Q rows base 59).take 5=[15,16,11,8,8] := by
    simpa only [vEight] using middle.q59
  have cut57zero : H rows base 57 5=0 := middle.acut.symm.trans chosen57.2
  have cut59zero : H rows base 59 5=0 := old.prior.prior.early.cut59
  have image61 := (take_value _ _ 5 4 (by decide) input60.q61).trans
    (Terminal61EightElevenFifteenSevenClosed.source60_image u60.val k60.val)
  have value61 : (Q rows base 61).getD 4 0=8 :=
    take_value _ _ 5 4 (by decide) old.q61
  have source60Cases := source60_eight_preimage u60.val k60.val
    (Nat.le_of_lt_succ u60.isLt) (Nat.le_of_lt_succ k60.isLt)
    (image61.symm.trans value61)
  have hw7 : 7≤width := by
    have uval := input60.uval
    by_cases enough : 7≤width
    · exact enough
    · have fixed : width=6 := by omega
      have tail := caps_scalar_tail width rows hc (base+60) (by omega)
      rw [fixed] at tail
      change (Q rows base 60).getD 5 0=scalar (base+60) at tail
      rcases hb with rfl | rfl | rfl
      · change (Q rows 0 60).getD 5 0=8 at tail
        omega
      · change (Q rows 80 60).getD 5 0=14 at tail
        omega
      · change (Q rows 160 60).getD 5 0=2 at tail
        omega
  have ports56 := edge_ports width (base+56) _ _
    (actual_edge width rows hc (base+56) (by omega))
  have ports57 := edge_ports width (base+57) _ _
    (actual_edge width rows hc (base+57) (by omega))
  have ports58 := edge_ports width (base+58) _ _
    (actual_edge width rows hc (base+58) (by omega))
  have ports59 := edge_ports width (base+59) _ _
    (actual_edge width rows hc (base+59) (by omega))
  let t := (Q rows base 56).getD 6 0
  let z := (Q rows base 57).getD 5 0
  let r := (Q rows base 58).getD 5 0
  let s := (Q rows base 59).getD 5 0
  have q56seven : (Q rows base 56).take 7=[14,12,15,9,3,u56.val,t] := by
    have extension := take_succ_getD (Q rows base 56) 6 (by rw [ports56.1]; omega)
    rw [input56.q56] at extension
    exact extension
  have tBound : t≤18 := ports56.2.2.1 t
    (List.mem_of_mem_take (by rw [q56seven]; simp))
  have q57six : (Q rows base 57).take 6=[8,9,5,13,5,z] := by
    have extension := take_succ_getD (Q rows base 57) 5 (by rw [ports57.1]; omega)
    rw [q57five] at extension
    exact extension
  have q58six : (Q rows base 58).take 6=[16,18,11,6,11,r] := by
    have extension := take_succ_getD (Q rows base 58) 5 (by rw [ports58.1]; omega)
    rw [q58five] at extension
    exact extension
  have q59six : (Q rows base 59).take 6=[15,16,11,8,8,s] := by
    have extension := take_succ_getD (Q rows base 59) 5 (by rw [ports59.1]; omega)
    rw [q59five] at extension
    exact extension
  obtain ⟨eta,etaCut,out56⟩ := actual_forward width rows hc base hb
    56 (by decide) 7 (by decide) hw7 6 (by decide)
  obtain ⟨E,Ecut,out57⟩ := actual_forward width rows hc base hb
    57 (by decide) 6 (by decide) hw6 6 (by decide)
  obtain ⟨F,Fcut,out58⟩ := actual_forward width rows hc base hb
    58 (by decide) 6 (by decide) hw6 6 (by decide)
  obtain ⟨G,Gcut,out59⟩ := actual_forward width rows hc base hb
    59 (by decide) 6 (by decide) hw6 6 (by decide)
  change (Q rows base 57).take 6=(step 56 ((Q rows base 56).take 7) eta.val).take 6 at out56
  change (Q rows base 58).take 6=(step 57 ((Q rows base 57).take 6) E.val).take 6 at out57
  change (Q rows base 59).take 6=(step 58 ((Q rows base 58).take 6) F.val).take 6 at out58
  change (Q rows base 60).take 6=(step 59 ((Q rows base 59).take 6) G.val).take 6 at out59
  have rec56 := actual_cut width rows hc (base+56) (by omega) 6 hw7 _ q56seven eta etaCut
  change H rows base 56 6=(t+eta.val)/10 at rec56
  have rec57 := actual_cut width rows hc (base+57) (by omega) 5 hw6 _ q57six E Ecut
  change H rows base 57 5=(z+E.val)/10 at rec57
  have rec58 := actual_cut width rows hc (base+58) (by omega) 5 hw6 _ q58six F Fcut
  change H rows base 58 5=(r+F.val)/10 at rec58
  have rec59 := actual_cut width rows hc (base+59) (by omega) 5 hw6 _ q59six G Gcut
  change H rows base 59 5=(s+G.val)/10 at rec59
  have rec60 := actual_cut width rows hc (base+60) (by omega) 5 hw6
    _ input60.q60 k60 input60.kcut
  change H rows base 60 5=(u60.val+k60.val)/10 at rec60
  have image57row : (Q rows base 58).take 6=
      (step 57 [8,9,5,13,5,z] E.val).take 6 := by
    simpa only [q57six] using out57
  have image58row : (Q rows base 59).take 6=
      (step 58 [16,18,11,6,11,r] F.val).take 6 := by
    simpa only [q58six] using out58
  have image59row : (Q rows base 60).take 6=
      (step 59 [15,16,11,8,8,s] G.val).take 6 := by
    simpa only [q59six] using out59
  have rImage : r=z%10+(z+E.val)%10 :=
    (take_value _ _ 6 5 (by decide) image57row).trans (image58 z E.val)
  have sImage : s=(r+1)%10+(11+(r+F.val)/10)%10 :=
    (take_value _ _ 6 5 (by decide) image58row).trans (image59 r F.val)
  have uImage : u60.val=s%10+(s+G.val)%10 :=
    input60.uval.trans
      ((take_value _ _ 6 5 (by decide) image59row).trans (image60 s G.val))
  have forced := late_preimage z E.val r F.val s G.val u60.val
    (Nat.le_of_lt_succ E.isLt) (Nat.le_of_lt_succ F.isLt)
    (Nat.le_of_lt_succ G.isLt) (rec57.symm.trans cut57zero)
    (rec59.symm.trans cut59zero) rImage sImage uImage source60Cases
  have uTen := forced.1
  have sFive := forced.2.1
  have Gzero := forced.2.2.1
  have zCases : z=1 ∨ z=6 := by
    rcases forced.2.2.2 with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have branches :
      (z=1 ∧ H rows base 57 6=1 ∧ r=3 ∧ H rows base 58 5=0) ∨
      (z=6 ∧ H rows base 57 6=0 ∧ r=12 ∧ H rows base 58 5=1) := by
    rcases forced.2.2.2 with h | h
    · refine Or.inl ⟨h.1,Ecut.symm.trans h.2.1,h.2.2,?_⟩
      rw [rec58,h.2.2]
      have bound := F.isLt
      omega
    · refine Or.inr ⟨h.1,Ecut.symm.trans h.2.1,h.2.2,?_⟩
      rw [rec58,h.2.2]
      have bound := F.isLt
      omega
  have fifth57 : (Q rows base 57).getD 4 0=5 :=
    take_value _ _ 5 4 (by decide) q57five
  have sourceImage := (take_value _ _ 5 4 (by decide) input56.q57).trans
    (Terminal57FiveThirteenIncoming.image_fifth u56.val A56.val)
  have source56Cases := source56_preimage u56.val A56.val
    (Nat.le_of_lt_succ u56.isLt) (Nat.le_of_lt_succ A56.isLt)
    (sourceImage.symm.trans fifth57)
  have image56row : (Q rows base 57).take 6=
      (step 56 [14,12,15,9,3,u56.val,t] eta.val).take 6 := by
    simpa only [q56seven] using out56
  have zImage := (take_value _ _ 6 5 (by decide) image56row).trans
    (moving56_image u56.val t eta.val)
  have same56 : A56.val=(t+eta.val)/10 := input56.acut.trans rec56
  rw [←same56] at zImage
  have sourceJoint := source56_seventh u56.val A56.val t eta.val z
    (Nat.le_of_lt_succ A56.isLt) tBound (Nat.le_of_lt_succ eta.isLt)
    source56Cases zCases same56 zImage
  have tCases : t=4 ∨ t=9 ∨ t=13 := by
    rcases sourceJoint with h | h
    · exact Or.inr (Or.inl h.2.2.2.1)
    · rcases h.2 with h | h
      · exact Or.inl h.1
      · exact Or.inr (Or.inr h.1)
  have hw8 : 8≤width := by
    by_cases enough : 8≤width
    · exact enough
    · have fixed : width=7 := by omega
      have tail := caps_scalar_tail width rows hc (base+56) (by omega)
      rw [fixed] at tail
      change t=scalar (base+56) at tail
      rcases hb with rfl | rfl | rfl
      · change t=14 at tail
        omega
      · change t=2 at tail
        omega
      · change t=8 at tail
        omega
  have cut60one : H rows base 60 5=1 := by
    rw [rec60,uTen]
    have bound := k60.isLt
    omega
  refine {
    prior := ⟨b61,c63,d64,e65,old⟩
    middle := ⟨w,x,v,a,b,c,d,middle⟩
    incoming56 := ⟨u56,A56,B57,input56⟩
    incoming60 := ⟨u60,k60,input60⟩
    trace := ⟨eta,E,F,G,{
      eta_cut := etaCut,E_cut := Ecut,F_cut := Fcut,G_cut := Gcut
      forward56 := out56,forward57 := out57,forward58 := out58,forward59 := out59
      same56 := rec56,same57 := rec57,same58 := rec58,same59 := rec59
      same60 := ?_ }⟩
    width_eight := hw8
    q57 := q57five,q58 := q58five,q59 := ?_,q60 := ?_
    cut57_five := cut57zero,cut59_six := Gcut.symm.trans Gzero
    cut60_five := cut60one,sixth56 := ?_
    branches57 := branches,incoming56_seventh := ?_ }
  · simpa only [input60.uval,input60.kcut] using rec60
  · simpa only [sFive] using q59six
  · simpa only [uTen] using input60.q60
  · simpa only [input56.uval] using source56Cases
  · simpa only [input56.uval,input56.acut,etaCut] using sourceJoint

theorem caps_phase57_thirteen_eleven_sixth57_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hthirteen : (Q rows base 57).getD 3 0=13)
    (heleven : (Q rows base 61).getD 2 0=11) :
    (Q rows base 57).getD 5 0∈[1,6] := by
  have p := caps_phase57_thirteen_eleven_eight_incoming_profile
    width rows hc base hb hfive hthirteen heleven
  rcases p.branches57 with h | h <;> simp [h.1]

theorem caps_phase57_thirteen_eleven_entry60
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hthirteen : (Q rows base 57).getD 3 0=13)
    (heleven : (Q rows base 61).getD 2 0=11) :
    (Q rows base 60).take 6=[11,14,3,17,16,10] := by
  exact (caps_phase57_thirteen_eleven_eight_incoming_profile
    width rows hc base hb hfive hthirteen heleven).q60

#print axioms caps_phase57_thirteen_eleven_eight_incoming_profile
#print axioms caps_phase57_thirteen_eleven_sixth57_values
#print axioms caps_phase57_thirteen_eleven_entry60
end W20ScalarT240.Terminal61EightElevenFifteenFifthEightIncoming
