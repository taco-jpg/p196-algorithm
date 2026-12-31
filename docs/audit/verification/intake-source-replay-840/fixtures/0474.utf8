import P196.W20ScalarT240.Terminal76OneSixthNextFifthElevenClosedAlgebra
import P196.W20ScalarT240.Terminal76OneSixthNextFifthActual
import P196.W20ScalarT240.MovingColumnTrap

namespace W20ScalarT240.Terminal76OneSixthNextFifthElevenClosed
open ColumnNormalization Terminal76OneSixthNextFifth PrefixNextBaseTransport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private abbrev actual_edge := p196SeventySixOneNextEdge

theorem columns_not_eleven
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (n76 v77 v78 v79 z0 : Nat) (A76 B77 C78 D79 : Fin 2)
    (p : ColumnProfile width rows base n76 v77 v78 v79 z0 A76 B77 C78 D79) :
    z0≠11 := by
  intro eleven
  have chosen : Flow v77 v78 v79 11 B77.val C78.val D79.val := by
    simpa only [eleven] using p.selected
  obtain ⟨r11,bone⟩ := flow_eleven_ports v77 v78 v79 B77 C78 D79 chosen
  have image : fifth77 n76 A76.val=11 := p.rimage.symm.trans r11
  obtain ⟨n9,aone⟩ := fifth77_eleven_inverse n76 A76.val p.bounds.1
    (Nat.le_of_lt_succ A76.isLt) image
  have raw76 : (Q rows base 76).take 6=[1,2,0,4,1,9] := by
    simpa only [n9] using p.q76
  have ht75 : base+75<240 := by rcases hb with rfl | rfl | rfl <;> omega
  have ht76 : base+76<240 := by rcases hb with rfl | rfl | rfl <;> omega
  have ht77 : base+77<240 := by rcases hb with rfl | rfl | rfl <;> omega
  have wrap75 : (base+75+1)%240=base+76 := by omega
  have wrap76 : (base+76+1)%240=base+77 := by omega
  have edge75 : edgeB width (base+75) (Q rows base 75) (Q rows base 76)=true := by
    have edge := actual_edge width rows hc (base+75) ht75
    simpa only [Q,wrap75] using edge
  have edge76 : edgeB width (base+76) (Q rows base 76) (Q rows base 77)=true := by
    have edge := actual_edge width rows hc (base+76) ht76
    simpa only [Q,wrap76] using edge
  have length76 : (Q rows base 76).length=width :=
    (edge_ports width (base+76) _ _ edge76).1
  have low76 : lowCarryAt (Q rows base 76)
      (leftLow (base+76) (cut (base+76))) 6=0 := by
    unfold lowCarryAt
    rw [raw76]
    exact low_prefix _ (leftLow_le_one _ _)
  have high76 : highCarryAt (Q rows base 76) (scalarCarry (base+76)) 6=1 :=
    p.acut.symm.trans aone
  have high77 : highCarryAt (Q rows base 77) (scalarCarry (base+77)) 5=1 :=
    p.bcut.symm.trans bone
  have value76 : (Q rows base 76).getD 5 0=9 := p.nvalue.symm.trans n9
  have previous76 : highDigitAt (Q rows base 76) (scalarCarry (base+76)) 5=0 := by
    calc
      _ = ((Q rows base 76).getD 5 0+
          highCarryAt (Q rows base 76) (scalarCarry (base+76)) 6)%10 :=
        highDigitAt_eq _ _ 5 (by rw [length76]; have bound := p.width_six; omega)
      _ = (9+1)%10 := by rw [value76,high76]
      _ = 0 := rfl
  have previous_time : base+76-1=base+75 := by omega
  have edgeA : edgeB width (base+76-1) (Q rows base 75) (Q rows base 76)=true := by
    simpa only [previous_time] using edge75
  have clock75 : clock (base+76-1)=0 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have advance75 : advance (base+76-1)≠1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have clock76 : clock (base+76)=1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have advance76 : advance (base+76)=1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have target77 : highCarryAt (Q rows base 77)
      (scalarCarry ((base+76+1)%240)) (6-1)=1 := by
    simpa only [wrap76] using high77
  exact MovingColumnTrap.moving_no_trap width (base+76)
    (Q rows base 75) (Q rows base 76) (Q rows base 77)
    edgeA edge76 clock75 advance75 clock76 advance76
    6 (by decide) p.width_six low76 high76 target77 previous76


/-- The complete89-witness profile is retained without replacing any source,
cut, wrapped row, or earlier history. Only the impossible fifth11 flow is removed. -/
structure OriginalProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (m y v z u r s k : Fin 19) (A B a b e alpha beta gamma f g h : Fin 2)
    (x73 u72 : Fin 19)
    (B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 : Fin 2)
    (u74 v75 w76 r77 y78 z79 t0 p2 : Nat)
    (j0 j1 j2 j3 j4 : Fin 2)
    (b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 : Fin 2)
    (s69 u70 v71 w72 : Nat) (A69 B70 C71 D72 : Fin 2)
    (z0 y1 : Nat) (J0 J1 J2 J3 J4 A0 A1 : Fin 2)
    (n76 v77 v78 v79 : Nat) (A76 B77 C78 D79 : Fin 2) : Prop where
  prior : Terminal76OneSixthNextFifth.OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79
  not_eleven : z0≠11
  fifth_values : z0∈[5,6,10]
  phase2_values : p2∈[4,5,13,14,15]

theorem profile_refined
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (m y v z u r s k : Fin 19) (A B a b e alpha beta gamma f g h : Fin 2)
    (x73 u72 : Fin 19)
    (B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 : Fin 2)
    (u74 v75 w76 r77 y78 z79 t0 p2 : Nat)
    (j0 j1 j2 j3 j4 : Fin 2)
    (b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 : Fin 2)
    (s69 u70 v71 w72 : Nat) (A69 B70 C71 D72 : Fin 2)
    (z0 y1 : Nat) (J0 J1 J2 J3 J4 A0 A1 : Fin 2)
    (n76 v77 v78 v79 : Nat) (A76 B77 C78 D79 : Fin 2)
    (old : Terminal76OneSixthNextFifth.OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79) :
    OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 := by
  have notEleven := columns_not_eleven width rows hc base hb
    n76 v77 v78 v79 z0 A76 B77 C78 D79 old.late
  have fifthValues := refined_fifth_values z0 old.late.fifth_values notEleven
  have phase2Values := refined_phase2_values z0 y1 p2 A1.val
    old.prior.fifth.selected fifthValues
  exact ⟨old,notEleven,fifthValues,phase2Values⟩

theorem caps_phase57_five_seventeen_four69two_next_fifth_refined_profile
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
    ∃ s69 u70 v71 w72 : Nat, ∃ A69 B70 C71 D72 : Fin 2,
    ∃ z0 y1 : Nat, ∃ J0 J1 J2 J3 J4 A0 A1 : Fin 2,
    ∃ n76 v77 v78 v79 : Nat, ∃ A76 B77 C78 D79 : Fin 2,
      OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,old⟩ :=
    Terminal76OneSixthNextFifth.caps_phase57_five_seventeen_four69two_next_fifth_profile
      width rows hc base hb hfive hseventeen hfifth hone htwo
  have full := profile_refined width rows hc base hb m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 old
  exact ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,full⟩

theorem caps_phase57_five_seventeen_four69two_next_fifth_refined_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17)
    (hone : (Q rows base 69).getD 2 0=1)
    (htwo : (Q rows base 69).getD 3 0=2) :
    (rows.getD (nextBase base) []).getD 4 0∈[5,6,10] ∧
    (Q rows (nextBase base) 2).getD 3 0∈[4,5,13,14,15] := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,full⟩ :=
    caps_phase57_five_seventeen_four69two_next_fifth_refined_profile
      width rows hc base hb hfive hseventeen hfifth hone htwo
  refine ⟨?_,?_⟩
  · simpa only [full.prior.late.zvalue] using full.fifth_values
  · simpa only [full.prior.prior.fifth.pvalue] using full.phase2_values

#print axioms columns_not_eleven
#print axioms profile_refined
#print axioms caps_phase57_five_seventeen_four69two_next_fifth_refined_profile
#print axioms caps_phase57_five_seventeen_four69two_next_fifth_refined_values
end W20ScalarT240.Terminal76OneSixthNextFifthElevenClosed
