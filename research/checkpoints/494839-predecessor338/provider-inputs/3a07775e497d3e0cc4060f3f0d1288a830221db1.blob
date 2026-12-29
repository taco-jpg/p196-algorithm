import P196.W20ScalarT240.Terminal17ElevenReturnProfile
import P196.W20ScalarT240.Terminal25TwoValues

namespace W20ScalarT240.Terminal17ElevenReturn
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def ReducedProfile (c e k : Nat) (q21 q22 q23 q24 q25 : List Nat) : Prop :=
  (c=0 ∧ e=0 ∧ k=1 ∧ q21=[9,5,13,7] ∧ q22=[18,11,6,15] ∧
    q23=[16,11,8,12] ∧ q24=[14,3,18,5] ∧ q25=[8,12,14]) ∨
  (c=1 ∧ e=1 ∧ k=0 ∧ q21=[9,5,13,8] ∧ q22=[18,11,6,18] ∧
    q23=[16,11,8,15] ∧ q24=[14,3,18,10] ∧ q25=[8,12,10])

private theorem row_third (q : List Nat) (r : Nat) (h : q=[8,12,r]) :
    q.getD 2 0=r := by rw [h]; rfl

theorem project_two_returns (c e k : Nat) (q21 q22 q23 q24 q25 : List Nat)
    (p : FollowingProfile c e k q21 q22 q23 q24 q25)
    (cover : q25.getD 2 0=10 ∨ q25.getD 2 0=14) :
    ReducedProfile c e k q21 q22 q23 q24 q25 := by
  have kb := p.1
  rcases p.2 with h | h | h
  · exact Or.inl h
  · rcases h with ⟨_hc,_he,_q21,_q22,_q23,_q24,q25eq⟩
    have r := row_third q25 (15+k) q25eq
    omega
  · rcases h with ⟨hc,he,q21eq,q22eq,q23eq,q24eq,q25eq⟩
    have r := row_third q25 (10+k) q25eq
    have k0 : k=0 := by omega
    exact Or.inr ⟨hc,he,k0,q21eq,q22eq,q23eq,
      by simpa only [k0,Nat.add_zero] using q24eq,
      by simpa only [k0,Nat.add_zero] using q25eq⟩

theorem reduced_cut_links (c e k a v u : Nat)
    (q21 q22 q23 q24 q25 : List Nat)
    (p : ReducedProfile c e k q21 q22 q23 q24 q25)
    (entry : Terminal25TripleFuture.Entry (q25.getD 2 0) a v u) :
    e=c ∧ c+k=1 ∧ a=k ∧ v=11 ∧ u=1 := by
  rcases p with ⟨hc,he,hk,_q21,_q22,_q23,_q24,q25eq⟩ |
    ⟨hc,he,hk,_q21,_q22,_q23,_q24,q25eq⟩
  · have r := row_third q25 14 q25eq
    rcases entry with h | h | h | h | h | h <;> omega
  · have r := row_third q25 10 q25eq
    rcases entry with h | h | h | h | h | h <;> omega

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

def ActualReducedProfile (rows : List (List Nat)) (base : Nat) : Prop :=
  ReducedProfile
    (highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 5)
    (highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 4)
    (highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 4)
    ((rows.getD (base+21) []).take 4) ((rows.getD (base+22) []).take 4)
    ((rows.getD (base+23) []).take 4) ((rows.getD (base+24) []).take 4)
    ((rows.getD (base+25) []).take 3)

def ActualCutLinks (rows : List (List Nat)) (base : Nat) : Prop :=
  highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 4=
    highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 5 ∧
  highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 5+
    highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 4=1 ∧
  highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 3=
    highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 4 ∧
  (rows.getD (base+29) []).getD 1 0=11 ∧
  highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 2=1

structure ActualClosedProfile (rows : List (List Nat)) (base : Nat) : Prop where
  prior : ActualProfile rows base
  reduced : ActualReducedProfile rows base
  links : ActualCutLinks rows base

theorem caps_low11_high13_eleven_return_closed
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=11) :
    ActualClosedProfile rows base := by
  have prior := caps_low11_high13_eleven_return_profile
    width rows hc base hb k11 hentry h13one hv
  have cover := Terminal25TwoValues.caps_phase25_two_values width rows hc base hb
  have reduced : ActualReducedProfile rows base := project_two_returns
    _ _ _ _ _ _ _ _ prior.following
    (by simpa only [take_getD _ 3 2 (by decide)] using cover)
  have links : ActualCutLinks rows base := reduced_cut_links
    _ _ _ _ _ _ _ _ _ _ _ reduced
    (by simpa only [take_getD _ 3 2 (by decide)] using prior.downstream.2.2.2)
  exact ⟨prior,reduced,links⟩

theorem caps_low11_high13_eleven_return_cuts
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=11) : ActualCutLinks rows base := by
  exact (caps_low11_high13_eleven_return_closed width rows hc base hb
    k11 hentry h13one hv).links

#print axioms project_two_returns
#print axioms reduced_cut_links
#print axioms caps_low11_high13_eleven_return_closed
#print axioms caps_low11_high13_eleven_return_cuts
end W20ScalarT240.Terminal17ElevenReturn
