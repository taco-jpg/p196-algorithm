import P196.W20ScalarT240.Terminal17ElevenSixthActual
import P196.W20ScalarT240.Terminal21ThirteenLowFourthActual

namespace W20ScalarT240.Terminal17ElevenReturn
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- c/e/k are the same actual H19cut5/H21cut4/H23cut4. -/
def FollowingProfile (c e k : Nat) (q21 q22 q23 q24 q25 : List Nat) : Prop :=
  k≤1 ∧
  ((c=0 ∧ e=0 ∧ k=1 ∧ q21=[9,5,13,7] ∧ q22=[18,11,6,15] ∧
    q23=[16,11,8,12] ∧ q24=[14,3,18,5] ∧ q25=[8,12,14]) ∨
   (c=0 ∧ e=1 ∧ q21=[9,5,13,7] ∧ q22=[18,11,6,16] ∧
    q23=[16,11,8,13] ∧ q24=[14,3,18,6+k] ∧ q25=[8,12,15+k]) ∨
   (c=1 ∧ e=1 ∧ q21=[9,5,13,8] ∧ q22=[18,11,6,18] ∧
    q23=[16,11,8,15] ∧ q24=[14,3,18,10+k] ∧ q25=[8,12,10+k]))

private theorem row_fourth (q : List Nat) (u : Nat) (h : q=[9,5,13,u]) :
    q.getD 3 0=u := by rw [h]; rfl

theorem profiles_following (b c d e B k D : Nat)
    (q18 q19 q20 q21 q22 q23 q24 q25 : List Nat)
    (up : Terminal17ElevenHighFifth.Profile 11 0 b c d e q18 q19 q20 q21)
    (down : Terminal21ThirteenLowFourth.Profile (q21.getD 3 0) e B k D q22 q23 q24 q25) :
    FollowingProfile c e k q21 q22 q23 q24 q25 := by
  refine ⟨down.2.1,?_⟩
  rcases up.2.2.2 with p | p | p | p | p
  · rcases p.1 with h | h <;> omega
  · rcases p.1 with h | h <;> omega
  · have q7 := p.2.2.2.2
    have u7 := row_fourth q21 7 q7
    rw [u7] at down
    rcases down.2.2.2 with r | r | r | r | r
    · rcases r.1 with h | h <;> omega
    · rcases r.1 with h | h <;> omega
    · rcases r.1 with h | h
      · omega
      · exact Or.inl ⟨p.2.1,h.2.1,r.2.1,q7,h.2.2,r.2.2⟩
    · rcases r.1 with h | h
      · omega
      · exact Or.inr (Or.inl ⟨p.2.1,h.2.1,q7,h.2.2,r.2⟩)
    · rcases r.1 with h | h | h <;> omega
  · have q8 := p.2.2.2.2.2
    have u8 := row_fourth q21 8 q8
    rw [u8] at down
    rcases down.2.2.2 with r | r | r | r | r
    · rcases r.1 with h | h <;> omega
    · rcases r.1 with h | h <;> omega
    · rcases r.1 with h | h <;> omega
    · rcases r.1 with h | h <;> omega
    · rcases r.1 with h | h | h
      · omega
      · omega
      · exact Or.inr (Or.inr ⟨p.2.1,p.2.2.1,q8,h.2.2,r.2⟩)
  · rcases p.1 with h | h <;> omega

def ReturnLinks (c e k r : Nat) : Prop :=
  k≤1 ∧ ((c=0 ∧ e=0 ∧ k=1 ∧ r=14) ∨
    (c=0 ∧ e=1 ∧ r=15+k) ∨ (c=1 ∧ e=1 ∧ r=10+k))

private theorem row_third (q : List Nat) (r : Nat) (h : q=[8,12,r]) :
    q.getD 2 0=r := by rw [h]; rfl

theorem following_links (c e k : Nat) (q21 q22 q23 q24 q25 : List Nat)
    (h : FollowingProfile c e k q21 q22 q23 q24 q25) :
    ReturnLinks c e k (q25.getD 2 0) := by
  refine ⟨h.1,?_⟩
  rcases h.2 with ⟨hc,he,hk,_q21,_q22,_q23,_q24,q25eq⟩ |
    ⟨hc,he,_q21,_q22,_q23,_q24,q25eq⟩ |
    ⟨hc,he,_q21,_q22,_q23,_q24,q25eq⟩
  · exact Or.inl ⟨hc,he,hk,row_third _ _ q25eq⟩
  · exact Or.inr (Or.inl ⟨hc,he,row_third _ _ q25eq⟩)
  · exact Or.inr (Or.inr ⟨hc,he,row_third _ _ q25eq⟩)

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

def ActualFollowing (rows : List (List Nat)) (base : Nat) : Prop :=
  FollowingProfile
    (highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 5)
    (highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 4)
    (highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 4)
    ((rows.getD (base+21) []).take 4) ((rows.getD (base+22) []).take 4)
    ((rows.getD (base+23) []).take 4) ((rows.getD (base+24) []).take 4)
    ((rows.getD (base+25) []).take 3)

def ActualReturnLinks (rows : List (List Nat)) (base : Nat) : Prop :=
  ReturnLinks
    (highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 5)
    (highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 4)
    (highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 4)
    ((rows.getD (base+25) []).getD 2 0)

structure ActualProfile (rows : List (List Nat)) (base : Nat) : Prop where
  sixth_upper : (rows.getD (base+17) []).getD 5 0≤9
  cut17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 5=0
  upstream : Terminal17ElevenHighFifth.ActualProfile rows base
  downstream : Terminal21ThirteenLowFourth.ActualProfile rows base
  following : ActualFollowing rows base

theorem caps_low11_high13_eleven_return_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=11) : ActualProfile rows base := by
  have upper := Terminal17ElevenSixth.caps_low11_high13_eleven_sixth_upper
    width rows hc base hb k11 hentry h13one hv
  have zero := Terminal17ElevenSixth.caps_low11_high13_eleven_cut5_zero
    width rows hc base hb k11 hentry h13one hv
  have up := Terminal17ElevenHighFifth.caps_low11_high13_fifth_profile
    width rows hc base hb k11 hentry h13one
  have down := Terminal21ThirteenLowFourth.caps_low11_high13_fourth_profile
    width rows hc base hb k11 hentry h13one
  have reduced := up
  unfold Terminal17ElevenHighFifth.ActualProfile at reduced
  rw [hv,zero] at reduced
  have following : ActualFollowing rows base := profiles_following
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ reduced
    (by simpa only [take_getD _ 4 3 (by decide)] using down.1)
  exact ⟨upper,zero,up,down,following⟩

theorem caps_low11_high13_eleven_phase25_links
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=11) : ActualReturnLinks rows base := by
  have p := caps_low11_high13_eleven_return_profile width rows hc base hb
    k11 hentry h13one hv
  have h := following_links _ _ _ _ _ _ _ _ p.following
  simpa only [ActualReturnLinks,take_getD _ 3 2 (by decide)] using h

#print axioms profiles_following
#print axioms following_links
#print axioms caps_low11_high13_eleven_return_profile
#print axioms caps_low11_high13_eleven_phase25_links
end W20ScalarT240.Terminal17ElevenReturn
