import P196.W20ScalarT240.Terminal65SeventeenElevenTwelveNineSixthActual
import P196.W20ScalarT240.Terminal73FourteenClosedActual

namespace W20ScalarT240.Terminal65SeventeenElevenTwelveNineFifteen
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat :=
  rows.getD (base+s) []

private abbrev actual_edge := p196LateLowerEdge
private abbrev take_succ_getD := p196SeventyThreeFourteenTakeSucc

structure OriginalProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (m y v z u r s k : Fin 19) (A B a b e alpha beta gamma f g h : Fin 2) : Prop where
  prior : Terminal65SeventeenElevenTwelveNineSixth.OriginalProfile
    width rows base m y v z u r s k A B a b e alpha beta gamma f g h
  future73 :
    ((Q rows base 69).getD 3 0=1 ∧ (Q rows base 73).getD 2 0∈[9,10,11,12]) ∨
    ((Q rows base 69).getD 3 0=2 ∧ (Q rows base 73).getD 2 0=15)
  literal73 : (Q rows base 69).getD 3 0=2 →
    (Q rows base 73).take 3=[11,12,15]

theorem profile_next
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (m y v z u r s k : Fin 19) (A B a b e alpha beta gamma f g h : Fin 2)
    (old : Terminal65SeventeenElevenTwelveNineSixth.OriginalProfile
      width rows base m y v z u r s k A B a b e alpha beta gamma f g h) :
    OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h := by
  have not14 : (Q rows base 73).getD 2 0≠14 :=
    Terminal73FourteenClosed.caps_phase73_third_ne_fourteen width rows hc base hb
  obtain ⟨a65,b66,c67,d68,late⟩ := old.prior.future
  have future :
      ((Q rows base 69).getD 3 0=1 ∧ (Q rows base 73).getD 2 0∈[9,10,11,12]) ∨
      ((Q rows base 69).getD 3 0=2 ∧ (Q rows base 73).getD 2 0=15) := by
    rcases late.future73 with one | two
    · exact Or.inl one
    · rcases two.2 with fourteen | fifteen
      · exact False.elim (not14 fourteen)
      · exact Or.inr ⟨two.1,fifteen⟩
  have literal : (Q rows base 69).getD 3 0=2 →
      (Q rows base 73).take 3=[11,12,15] := by
    intro two
    have third : (Q rows base 73).getD 2 0=15 := by
      rcases future with one | second
      · omega
      · exact second.2
    have hw3 : 3≤width :=
      Nat.le_trans (by decide : 3≤8) old.width_eight
    have pair : (Q rows base 73).take 2=[11,12] :=
      Terminal73PairFrom72.caps_pair73_eq12 width rows hc base hb hw3
    have ports := edge_ports width (base+73) _ _
      (actual_edge width rows hc (base+73) (by omega))
    have len73 : (Q rows base 73).length=width := ports.1
    calc
      _ = (Q rows base 73).take 2 ++ [(Q rows base 73).getD 2 0] :=
        take_succ_getD _ 2 (by rw [len73]; omega)
      _ = [11,12,15] := by rw [pair,third]; rfl
  exact ⟨old,future,literal⟩

theorem caps_phase57_five_seventeen_fifth_seventeen_third69_one_fifteen_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17)
    (hone : (Q rows base 69).getD 2 0=1) :
    ∃ m y v z u r s k : Fin 19, ∃ A B a b e alpha beta gamma f g h : Fin 2,
      OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,old⟩ :=
    Terminal65SeventeenElevenTwelveNineSixth.caps_phase57_five_seventeen_fifth_seventeen_third69_one_sixth65_profile
      width rows hc base hb hfive hseventeen hfifth hone
  exact ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,
    profile_next width rows hc base hb m y v z u r s k A B a b e alpha beta gamma f g h old⟩

theorem caps_phase57_five_seventeen_fifth_seventeen_four69two_third73_fifteen
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17)
    (hone : (Q rows base 69).getD 2 0=1)
    (htwo : (Q rows base 69).getD 3 0=2) :
    (Q rows base 73).getD 2 0=15 := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,p⟩ :=
    caps_phase57_five_seventeen_fifth_seventeen_third69_one_fifteen_profile
      width rows hc base hb hfive hseventeen hfifth hone
  rcases p.future73 with one | two
  · omega
  · exact two.2

theorem caps_phase57_five_seventeen_fifth_seventeen_four69two_prefix73
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17)
    (hone : (Q rows base 69).getD 2 0=1)
    (htwo : (Q rows base 69).getD 3 0=2) :
    (Q rows base 73).take 3=[11,12,15] := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,p⟩ :=
    caps_phase57_five_seventeen_fifth_seventeen_third69_one_fifteen_profile
      width rows hc base hb hfive hseventeen hfifth hone
  exact p.literal73 htwo

#print axioms profile_next
#print axioms caps_phase57_five_seventeen_fifth_seventeen_third69_one_fifteen_profile
#print axioms caps_phase57_five_seventeen_fifth_seventeen_four69two_third73_fifteen
#print axioms caps_phase57_five_seventeen_fifth_seventeen_four69two_prefix73
end W20ScalarT240.Terminal65SeventeenElevenTwelveNineFifteen
