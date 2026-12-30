import P196.W20ScalarT240.Terminal13LowFifthEight
import P196.W20ScalarT240.Terminal21SelectedFutureActual

namespace W20ScalarT240.Terminal13HighTwelveFuture
open ColumnNormalization Terminal17LowFourth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun r : List Nat => r.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem profile_twelve_seventeen
    (k v a b c d e : Nat) (q14 q15 q16 q17 : List Nat)
    (profile : Terminal13LowFifth.Profile k v a b c d e q14 q15 q16 q17)
    (hv : v=12) : q17=[10,7,8,11] := by
  rcases profile with p | p | p | p | p | p | p | p |
    p | p | p | p | p | p | p | p
  all_goals
    first
    | exact p.2.2.2.2.2.2.2
    | omega

def TwelveSelectedProfile (a c e : Nat) (q18 q19 q20 q21 : List Nat) : Prop :=
  c=0 ∧
  ((a=0 ∧ e=0 ∧ q18=[1,15,17,2] ∧ q19=[6,7,14,10] ∧
      q20=[12,15,9,1] ∧ q21=[9,5,11]) ∨
   (a=1 ∧ q18=[1,15,17,3] ∧ q19=[6,7,14,11] ∧
      q20=[12,15,9,3] ∧ q21=[9,5,13]))

private theorem selected_eleven
    (w a c e : Nat) (q18 q19 q20 q21 : List Nat)
    (selected : SelectedHighProfile w a c e q18 q19 q20 q21)
    (hw : w=11) : TwelveSelectedProfile a c e q18 q19 q20 q21 := by
  rcases selected with p | p | p
  · rcases p with ⟨_,a0,c0,e0,q18eq,q19eq,q20eq,q21eq⟩
    exact ⟨c0,Or.inl ⟨a0,e0,q18eq,q19eq,q20eq,q21eq⟩⟩
  · rcases p with ⟨_,a1,c0,q18eq,q19eq,q20eq,q21eq⟩
    exact ⟨c0,Or.inr ⟨a1,q18eq,q19eq,q20eq,q21eq⟩⟩
  · omega

def TwelveFutureProfile (r e c d : Nat) (q22 q23 q24 q25 : List Nat) : Prop :=
  (r=11 ∧ e=0 ∧ c=0 ∧ d=0 ∧
    q22=[18,11,2] ∧ q23=[16,11,4] ∧ q24=[14,3,9] ∧ q25=[8,12]) ∨
  (r=13 ∧ e=0 ∧ c=1 ∧
    q22=[18,11,6] ∧ q23=[16,11,8] ∧ q24=[14,3,18] ∧ q25=[8,12]) ∨
  (r=13 ∧ e=1 ∧ c=0 ∧ d=0 ∧
    q22=[18,11,7] ∧ q23=[16,11,9] ∧ q24=[14,3,9] ∧ q25=[8,12])

private theorem future_two
    (r e c d : Nat) (q22 q23 q24 q25 : List Nat)
    (future : Terminal21SelectedFuture.FutureProfile r e c d q22 q23 q24 q25)
    (cover : r=11 ∨ r=13) : TwelveFutureProfile r e c d q22 q23 q24 q25 := by
  rcases future with p | p | p | p | p
  · exact Or.inl p
  · exact Or.inr (Or.inl p)
  · exact Or.inr (Or.inr p)
  · omega
  · omega

theorem caps_low11_high13_phase17_eleven
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1) :
    (rows.getD (base+17) []).take 4=[10,7,8,11] := by
  have hw := Terminal11LowWidthBoundary.caps_low11_width_six
    width rows hc base hb k11 hentry
  have twelve := Terminal13LowFifthEight.caps_low11_high13_twelve
    width rows hc base hb k11 hentry h13one
  have value12 : (rows.getD (base+13) []).getD 4 0=12 :=
    take_value _ _ 5 4 (by decide) twelve.1
  obtain ⟨k,v,a,b,c,d,e,_ka,vv,_aa,_ba,_ca,_da,_ea,_q13,profile⟩ :=
    Terminal13LowFifth.caps_phase13_low_fifth_profile
      width rows hc base hb (Nat.le_trans (by decide) hw) k11 hentry
  exact profile_twelve_seventeen k.val v.val a.val b.val c.val d.val e.val
    _ _ _ _ profile (vv.trans value12)

theorem caps_low11_high13_selected_twelve
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1) :
    TwelveSelectedProfile
      (highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 4)
      (highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 4)
      (highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 3)
      ((rows.getD (base+18) []).take 4) ((rows.getD (base+19) []).take 4)
      ((rows.getD (base+20) []).take 4) ((rows.getD (base+21) []).take 3) := by
  have hw := Terminal11LowWidthBoundary.caps_low11_width_six
    width rows hc base hb k11 hentry
  have selected := Terminal13LowFifthFuture.caps_low11_high13_selected
    width rows hc base hb (Nat.le_trans (by decide) hw) k11 hentry h13one
  have q17 := caps_low11_high13_phase17_eleven width rows hc base hb k11 hentry h13one
  have eleven : (rows.getD (base+17) []).getD 3 0=11 :=
    take_value _ _ 4 3 (by decide) q17
  exact selected_eleven _ _ _ _ _ _ _ _ selected eleven

theorem caps_low11_high13_cut19_zero
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1) :
    highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 4=0 :=
  (caps_low11_high13_selected_twelve width rows hc base hb k11 hentry h13one).1

theorem caps_low11_high13_third_two_cover
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1) :
    (rows.getD (base+21) []).getD 2 0=11 ∨ (rows.getD (base+21) []).getD 2 0=13 := by
  have selected := caps_low11_high13_selected_twelve width rows hc base hb k11 hentry h13one
  rcases selected.2 with p | p
  · rcases p with ⟨_,_,_,_,_,q21⟩
    exact Or.inl (take_value _ _ 3 2 (by decide) q21)
  · rcases p with ⟨_,_,_,_,q21⟩
    exact Or.inr (take_value _ _ 3 2 (by decide) q21)

theorem caps_low11_high13_three_futures
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1) :
    TwelveFutureProfile
      ((rows.getD (base+21) []).getD 2 0)
      (highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 3)
      (highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 3)
      (highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 3)
      ((rows.getD (base+22) []).take 3) ((rows.getD (base+23) []).take 3)
      ((rows.getD (base+24) []).take 3) ((rows.getD (base+25) []).take 2) := by
  have hw := Terminal11LowWidthBoundary.caps_low11_width_six
    width rows hc base hb k11 hentry
  have future := Terminal21SelectedFuture.caps_low11_high13_future
    width rows hc base hb (Nat.le_trans (by decide) hw) k11 hentry h13one
  have cover := caps_low11_high13_third_two_cover width rows hc base hb k11 hentry h13one
  exact future_two _ _ _ _ _ _ _ _ future cover

#print axioms caps_low11_high13_phase17_eleven
#print axioms caps_low11_high13_selected_twelve
#print axioms caps_low11_high13_cut19_zero
#print axioms caps_low11_high13_third_two_cover
#print axioms caps_low11_high13_three_futures
end W20ScalarT240.Terminal13HighTwelveFuture
