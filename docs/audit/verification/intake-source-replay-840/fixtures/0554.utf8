import P196.W20ScalarT240.Terminal65SeventeenElevenTwelveNineFifteenActual
import P196.W20ScalarT240.Terminal73FifteenLateRefinedActual
import P196.W20ScalarT240.Terminal73ElevenNextSixTwoActual
import P196.W20ScalarT240.Terminal2FifteenEightActual

namespace W20ScalarT240.Terminal65SeventeenElevenTwelveNineNextFifteen
open ColumnNormalization PrefixNextBaseTransport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat :=
  rows.getD (base+s) []

/-- The original phase57 history, complete late73 history, wrapped early
history, and phase2 incoming/future history stay attached to the same rows.
The early phase2/3/4 cut3 witnesses are explicitly joined by their actual
carry identities; no old late cut is silently reused as an early cut. -/
structure OriginalProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (m y v z u r s k : Fin 19) (A B a b e alpha beta gamma f g h : Fin 2)
    (x73 u72 : Fin 19)
    (B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 : Fin 2)
    (u74 v75 w76 r77 y78 z79 t0 p2 : Nat)
    (j0 j1 j2 j3 j4 : Fin 2)
    (b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 : Fin 2) : Prop where
  prior : Terminal65SeventeenElevenTwelveNineFifteen.OriginalProfile
    width rows base m y v z u r s k A B a b e alpha beta gamma f g h
  four69_two : (Q rows base 69).getD 3 0=2
  late : Terminal73FifteenLateRefined.ActualProfile
    width rows base x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77
      f78 g79 u74 v75 w76 r77 y78 z79 t0
  early : Terminal73ElevenNextSixTwo.BaseProfile
    width rows (nextBase base) t0 j0 j1 j2 j3 j4
  incoming : Terminal2FifteenPorts.ReturnProfile width rows (nextBase base) p2
    b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10
  next_fourth : t0=1 ∨ t0=10
  phase2_fourth : p2∈[4,5,6,13,14,15]
  cut2_join : b2=j2
  cut3_join : c3=j3
  cut4_join : d4=j4
  next_row : (rows.getD (nextBase base) []).take 4=[17,3,6,t0]
  phase2 : (Q rows (nextBase base) 2).take 3=[3,9,15]
  phase5 : (Q rows (nextBase base) 5).take 2=[7,10]
  phase1_cut3_zero : highCarryAt (Q rows (nextBase base) 1)
    (scalarCarry (nextBase base+1)) 3=0
  phase2_cut2_one : highCarryAt (Q rows (nextBase base) 2)
    (scalarCarry (nextBase base+2)) 2=1
  phase3_cut3_one : highCarryAt (Q rows (nextBase base) 3)
    (scalarCarry (nextBase base+3)) 3=1
  time2 : (base+82)%240=nextBase base+2
  time5 : (base+85)%240=nextBase base+5

theorem profile_next
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (m y v z u r s k : Fin 19) (A B a b e alpha beta gamma f g h : Fin 2)
    (old : Terminal65SeventeenElevenTwelveNineFifteen.OriginalProfile
      width rows base m y v z u r s k A B a b e alpha beta gamma f g h)
    (two : (Q rows base 69).getD 3 0=2) :
    ∃ x73 u72 : Fin 19,
    ∃ B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 : Fin 2,
    ∃ u74 v75 w76 r77 y78 z79 t0 p2 : Nat,
    ∃ j0 j1 j2 j3 j4 : Fin 2,
    ∃ b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 : Fin 2,
      OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h
        x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79
        u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4
        b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 := by
  have literal73 : (Q rows base 73).take 3=[11,12,15] := old.literal73 two
  obtain ⟨x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,
      u74,v75,w76,r77,y78,z79,t0,late⟩ :=
    Terminal73FifteenLateRefined.caps_phase73_fifteen_late_refined_profile
      width rows hc base hb literal73
  have allowed := nextBase_allowed base hb
  have next_row : (rows.getD (nextBase base) []).take 4=[17,3,6,t0] :=
    late.qnext
  obtain ⟨j0,j1,j2,j3,j4,early⟩ :=
    Terminal73ElevenNextSixTwo.caps_base_six_two_profile
      width rows hc (nextBase base) allowed t0 next_row
  have choice : t0=1 ∨ t0=10 := by
    rcases early.selected with one | ten
    · exact Or.inl one.1
    · exact Or.inr ten.1
  have phase2 : (Q rows (nextBase base) 2).take 3=[3,9,15] := by
    have q2 := early.prior.prior.q2
    rcases early.selected with one | ten
    · simpa only [one.1,one.2.1,Terminal0SixEarly.third2,
        Terminal0SixEarly.third1] using q2
    · simpa only [ten.1,ten.2.1,Terminal0SixEarly.third2,
        Terminal0SixEarly.third1] using q2
  obtain ⟨b2,c3,d4,p2,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,incoming,values⟩ :=
    Terminal2FifteenEight.caps_phase2_fifteen_six_profile
      width rows hc (nextBase base) allowed phase2
  have join2 : b2=j2 := Fin.ext
    (incoming.incoming.prior.bcut.trans early.prior.prior.bcut.symm)
  have join3 : c3=j3 := Fin.ext
    (incoming.incoming.prior.ccut.trans early.prior.prior.ccut.symm)
  have join4 : d4=j4 := Fin.ext
    (incoming.incoming.prior.dcut.trans early.prior.prior.dcut.symm)
  have time2 : (base+82)%240=nextBase base+2 := by
    simpa only [Nat.add_assoc] using nextBase_index base 2 hb (by decide)
  have time5 : (base+85)%240=nextBase base+5 := by
    simpa only [Nat.add_assoc] using nextBase_index base 5 hb (by decide)
  refine ⟨x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,
    u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,
    b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,?_⟩
  exact {
    prior := old
    four69_two := two
    late := late
    early := early
    incoming := incoming
    next_fourth := choice
    phase2_fourth := values
    cut2_join := join2
    cut3_join := join3
    cut4_join := join4
    next_row := next_row
    phase2 := phase2
    phase5 := early.phase5_ten
    phase1_cut3_zero := early.prior.prior.phase1_cut3_zero
    phase2_cut2_one := early.prior.prior.inlet2
    phase3_cut3_one := incoming.incoming.prior.phase3_cut3_one
    time2 := time2
    time5 := time5 }

theorem caps_phase57_five_seventeen_four69two_next_fifteen_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17)
    (hone : (Q rows base 69).getD 2 0=1)
    (htwo : (Q rows base 69).getD 3 0=2) :
    ∃ m y v z u r s k : Fin 19, ∃ A B a b e alpha beta gamma f g h : Fin 2,
    ∃ x73 u72 : Fin 19,
    ∃ B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 : Fin 2,
    ∃ u74 v75 w76 r77 y78 z79 t0 p2 : Nat,
    ∃ j0 j1 j2 j3 j4 : Fin 2,
    ∃ b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 : Fin 2,
      OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h
        x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79
        u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4
        b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,old⟩ :=
    Terminal65SeventeenElevenTwelveNineFifteen.caps_phase57_five_seventeen_fifth_seventeen_third69_one_fifteen_profile
      width rows hc base hb hfive hseventeen hfifth hone
  obtain ⟨x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,
    u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,
    b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,profile⟩ :=
    profile_next width rows hc base hb m y v z u r s k A B a b e alpha beta gamma f g h old htwo
  exact ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,
    x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,
    u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,
    b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,profile⟩

theorem caps_phase57_five_seventeen_four69two_wrapped_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17)
    (hone : (Q rows base 69).getD 2 0=1)
    (htwo : (Q rows base 69).getD 3 0=2) :
    (∃ n : Nat, (n=1 ∨ n=10) ∧
      (rows.getD ((base+80)%240) []).take 4=[17,3,6,n]) ∧
    (∃ p : Nat, p∈[4,5,6,13,14,15] ∧
      (rows.getD ((base+82)%240) []).take 4=[3,9,15,p]) ∧
    (∃ t : Nat, t∈[3,6,8] ∧
      (rows.getD ((base+85)%240) []).take 3=[7,10,t]) ∧
    highCarryAt (rows.getD ((base+81)%240) [])
      (scalarCarry ((base+81)%240)) 3=0 ∧
    highCarryAt (rows.getD ((base+82)%240) [])
      (scalarCarry ((base+82)%240)) 2=1 ∧
    highCarryAt (rows.getD ((base+83)%240) [])
      (scalarCarry ((base+83)%240)) 3=1 := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,
    x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,
    u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,
    b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,profile⟩ :=
    caps_phase57_five_seventeen_four69two_next_fifteen_profile
      width rows hc base hb hfive hseventeen hfifth hone htwo
  have time1 : (base+81)%240=nextBase base+1 := by
    simpa only [Nat.add_assoc] using nextBase_index base 1 hb (by decide)
  have time3 : (base+83)%240=nextBase base+3 := by
    simpa only [Nat.add_assoc] using nextBase_index base 3 hb (by decide)
  refine ⟨⟨t0,profile.next_fourth,profile.next_row⟩,
    ⟨p2,profile.phase2_fourth,?_⟩,?_,?_,?_,?_⟩
  · rw [profile.time2]
    exact profile.incoming.incoming.source_four
  · refine ⟨_,profile.incoming.phase5_values,?_⟩
    rw [profile.time5]
    exact profile.incoming.incoming.q5
  · rw [time1]
    exact profile.phase1_cut3_zero
  · rw [profile.time2]
    exact profile.phase2_cut2_one
  · rw [time3]
    exact profile.phase3_cut3_one

#print axioms profile_next
#print axioms caps_phase57_five_seventeen_four69two_next_fifteen_profile
#print axioms caps_phase57_five_seventeen_four69two_wrapped_values
end W20ScalarT240.Terminal65SeventeenElevenTwelveNineNextFifteen
