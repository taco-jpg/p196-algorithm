import P196.W20ScalarT240.Terminal65SeventeenElevenTwelveNineActual
import P196.W20ScalarT240.Terminal73ThirteenIncomingClosedActual
import P196.W20ScalarT240.Terminal73SixteenClosedActual

namespace W20ScalarT240.Terminal65SeventeenElevenTwelveNineRefined
open Terminal65SeventeenElevenTwelveNine
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem remaining (z : Nat) (values : z∈[13,14,15,16])
    (not13 : z≠13) (not16 : z≠16) : z=14 ∨ z=15 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at values
  omega

private theorem union_values (x z : Nat)
    (ports : (x=1 ∧ z∈[9,10,11,12]) ∨ (x=2 ∧ (z=14 ∨ z=15))) :
    z∈[9,10,11,12,14,15] := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ports ⊢
  omega

structure ActualProfile (rows : List (List Nat)) (base : Nat) (a b c d : Fin 2) : Prop where
  prior : Terminal65SeventeenElevenTwelveNine.ActualProfile rows base a b c d
  future73 :
    ((Q rows base 69).getD 3 0=1 ∧ (Q rows base 73).getD 2 0∈[9,10,11,12]) ∨
    ((Q rows base 69).getD 3 0=2 ∧
      ((Q rows base 73).getD 2 0=14 ∨ (Q rows base 73).getD 2 0=15))

theorem profile_refined
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (a b c d : Fin 2)
    (p : Terminal65SeventeenElevenTwelveNine.ActualProfile rows base a b c d) :
    ActualProfile rows base a b c d := by
  have not13 := Terminal73ThirteenIncomingClosed.caps_phase73_third_ne_thirteen
    width rows hc base hb
  have not16 := Terminal73SixteenClosed.caps_phase73_third_ne_sixteen
    width rows hc base hb
  have future :
      ((Q rows base 69).getD 3 0=1 ∧ (Q rows base 73).getD 2 0∈[9,10,11,12]) ∨
      ((Q rows base 69).getD 3 0=2 ∧
        ((Q rows base 73).getD 2 0=14 ∨ (Q rows base 73).getD 2 0=15)) := by
    rcases p.future73 with one | two
    · exact Or.inl one
    · exact Or.inr ⟨two.1,remaining _ two.2 not13 not16⟩
  exact ⟨p,future⟩

theorem caps_phase65_seventeen_eleven_twelve_nine_refined_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 65).take 5=[5,17,11,12,9])
    (zero : H rows base 65 5=0) :
    ∃ a b c d : Fin 2, ActualProfile rows base a b c d := by
  obtain ⟨a,b,c,d,p⟩ := caps_phase65_seventeen_eleven_twelve_nine_profile
    width rows hc base hb entry zero
  exact ⟨a,b,c,d,profile_refined width rows hc base hb a b c d p⟩

structure OriginalProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (m y v z u r s k : Fin 19) (A B a b e alpha beta gamma f g h : Fin 2) : Prop where
  prior : Terminal65SeventeenElevenTwelveNine.OriginalProfile
    width rows base m y v z u r s k A B a b e alpha beta gamma f g h
  future : ∃ a65 b66 c67 d68 : Fin 2, ActualProfile rows base a65 b66 c67 d68

theorem caps_phase57_five_seventeen_fifth_seventeen_third69_one_refined_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17)
    (hone : (Q rows base 69).getD 2 0=1) :
    ∃ m y v z u r s k : Fin 19, ∃ A B a b e alpha beta gamma f g h : Fin 2,
      OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,p⟩ :=
    caps_phase57_five_seventeen_fifth_seventeen_third69_one_profile
      width rows hc base hb hfive hseventeen hfifth hone
  obtain ⟨a65,b66,c67,d68,future⟩ := p.future
  exact ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,
    ⟨p,⟨a65,b66,c67,d68,profile_refined width rows hc base hb a65 b66 c67 d68 future⟩⟩⟩

theorem caps_phase57_five_seventeen_fifth_seventeen_third73_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17)
    (hone : (Q rows base 69).getD 2 0=1) :
    (Q rows base 73).getD 2 0∈[9,10,11,12,14,15] := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,p⟩ :=
    caps_phase57_five_seventeen_fifth_seventeen_third69_one_refined_profile
      width rows hc base hb hfive hseventeen hfifth hone
  obtain ⟨a65,b66,c67,d68,future⟩ := p.future
  exact union_values _ _ future.future73

theorem caps_phase57_five_seventeen_fifth_seventeen_fourth69_two_future
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17)
    (hone : (Q rows base 69).getD 2 0=1)
    (htwo : (Q rows base 69).getD 3 0=2) :
    (Q rows base 73).getD 2 0=14 ∨ (Q rows base 73).getD 2 0=15 := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,p⟩ :=
    caps_phase57_five_seventeen_fifth_seventeen_third69_one_refined_profile
      width rows hc base hb hfive hseventeen hfifth hone
  obtain ⟨a65,b66,c67,d68,future⟩ := p.future
  rcases future.future73 with one | two
  · have bad : (1 : Nat)=2 := one.1.symm.trans htwo
    cases bad
  · exact two.2

#print axioms profile_refined
#print axioms caps_phase65_seventeen_eleven_twelve_nine_refined_profile
#print axioms caps_phase57_five_seventeen_fifth_seventeen_third69_one_refined_profile
#print axioms caps_phase57_five_seventeen_fifth_seventeen_third73_values
#print axioms caps_phase57_five_seventeen_fifth_seventeen_fourth69_two_future
end W20ScalarT240.Terminal65SeventeenElevenTwelveNineRefined
