import P196.W20ScalarT240.Terminal57FiveSeventeenFifthSeventeenForwardActual
import P196.W20ScalarT240.Terminal69TenFourthActual
import P196.W20ScalarT240.Terminal69OneFourthActual

namespace W20ScalarT240.Terminal57FiveSeventeenSixtyNineJoined
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat := rows.getD (base+s) []

def Prior (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop :=
  ∃ m y v z u r s k : Fin 19, ∃ A B a b e alpha beta gamma : Fin 2,
    Terminal57FiveSeventeenFifthSeventeenForward.ActualProfile
      width rows base m y v z u r s k A B a b e alpha beta gamma

def LateCover (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop :=
  ((Q rows base 69).getD 2 0=1 ∧
    ∃ w : Fin 19, ∃ a b c d : Fin 2,
      Terminal69OneFourth.ActualProfile rows base w a b c d) ∨
  (∃ w : Fin 19, ∃ a b c d : Fin 2,
    Terminal69TenFourth.ActualProfile width rows base
      ((Q rows base 69).getD 2 0) w a b c d)

def Relation (rows : List (List Nat)) (base : Nat) : Prop :=
  ((Q rows base 69).getD 2 0=1 ∧
    Terminal69OneFourth.Selected
      ((Q rows base 69).getD 3 0) ((Q rows base 73).getD 2 0)) ∨
  Terminal69TenFourth.Selected ((Q rows base 69).getD 2 0)
    ((Q rows base 69).getD 3 0) ((Q rows base 73).getD 2 0)

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Prior width rows base
  later73 : ∃ z73 : Fin 19, ∃ A B C : Fin 2,
    Terminal73ThirdLower.ActualProfile width rows base z73 A B C
  q69 : (Q rows base 69).take 3=[12,10,(Q rows base 69).getD 2 0]
  source_values : (Q rows base 69).getD 2 0=1 ∨
    (Q rows base 69).getD 2 0=3 ∨ (Q rows base 69).getD 2 0=5 ∨
    (Q rows base 69).getD 2 0=7
  late : LateCover width rows base
  lower73 : 11≤(Q rows base 73).getD 2 0
  upper73 : (Q rows base 73).getD 2 0≤16
  relation : Relation rows base

theorem profile_joined
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (prior : Prior width rows base) : ActualProfile width rows base := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,p⟩ := prior
  obtain ⟨x,a61,b62,c63,d64,later⟩ := p.forward
  let z69 := (Q rows base 69).getD 2 0
  have q69 : (Q rows base 69).take 3=[12,10,z69] := later.q69
  have values : z69=1 ∨ z69=3 ∨ z69=5 ∨ z69=7 := by
    have ports := later.ports69
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at ports
    change (Q rows base 69).getD 2 0=1 ∨
      (Q rows base 69).getD 2 0=3 ∨ (Q rows base 69).getD 2 0=5 ∨
      (Q rows base 69).getD 2 0=7
    omega
  obtain ⟨z73,A73,B73,C73,lowerProfile⟩ :=
    Terminal73ThirdLower.caps_phase73_third_lower_profile width rows hc base hb
  have lower : 11≤(Q rows base 73).getD 2 0 := by
    simpa only [lowerProfile.zval] using lowerProfile.lower
  have rawUpper : (Q rows base 73).getD 2 0≤18 := by
    have bound := z73.isLt
    rw [lowerProfile.zval] at bound
    omega
  have banned := Terminal73SeventeenEighteenClosed.caps_phase73_third_not_seventeen_eighteen
    width rows hc base hb
  have not17 : (Q rows base 73).getD 2 0≠17 := by
    intro h
    exact banned (by simp only [h,List.mem_cons,List.not_mem_nil,or_false])
  have not18 : (Q rows base 73).getD 2 0≠18 := by
    intro h
    exact banned (by simp only [h,List.mem_cons,List.not_mem_nil,or_false])
  have upper : (Q rows base 73).getD 2 0≤16 := by omega
  have joined : LateCover width rows base ∧ Relation rows base := by
    by_cases one : z69=1
    · have entry1 : (Q rows base 69).take 3=[12,10,1] := by
        simpa only [one] using q69
      obtain ⟨w,a69,b70,c71,d72,oneProfile⟩ :=
        Terminal69OneFourth.caps_phase69_one_fourth_profile width rows hc base hb entry1
      have relation := Terminal69OneFourth.caps_phase69_one_fourth_seventy_three_relation
        width rows hc base hb entry1
      exact ⟨Or.inl ⟨one,w,a69,b70,c71,d72,oneProfile⟩,
        Or.inl ⟨one,relation⟩⟩
    · have others : z69=3 ∨ z69=5 ∨ z69=7 := by omega
      obtain ⟨w,a69,b70,c71,d72,tenProfile⟩ :=
        Terminal69TenFourth.caps_phase69_ten_fourth_profile
          width rows hc base hb z69 others q69
      have relation : Terminal69TenFourth.Selected z69
          ((Q rows base 69).getD 3 0) ((Q rows base 73).getD 2 0) := by
        simpa only [tenProfile.wval] using tenProfile.selected
      exact ⟨Or.inr ⟨w,a69,b70,c71,d72,tenProfile⟩,Or.inr relation⟩
  exact {
    prior := ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,p⟩
    later73 := ⟨z73,A73,B73,C73,lowerProfile⟩
    q69 := q69
    source_values := values
    late := joined.1
    lower73 := lower
    upper73 := upper
    relation := joined.2 }

theorem caps_phase57_five_seventeen_fifth_seventeen_joined_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17) :
    ActualProfile width rows base := by
  have prior := Terminal57FiveSeventeenFifthSeventeenForward.caps_phase57_five_seventeen_fifth_seventeen_forward_profile
    width rows hc base hb hfive hseventeen hfifth
  exact profile_joined width rows hc base hb prior

theorem caps_phase57_five_seventeen_fifth_seventeen_joined_relation
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17) :
    Relation rows base ∧ 11≤(Q rows base 73).getD 2 0 ∧
      (Q rows base 73).getD 2 0≤16 := by
  have p := caps_phase57_five_seventeen_fifth_seventeen_joined_profile
    width rows hc base hb hfive hseventeen hfifth
  exact ⟨p.relation,p.lower73,p.upper73⟩

#print axioms profile_joined
#print axioms caps_phase57_five_seventeen_fifth_seventeen_joined_profile
#print axioms caps_phase57_five_seventeen_fifth_seventeen_joined_relation
end W20ScalarT240.Terminal57FiveSeventeenSixtyNineJoined
