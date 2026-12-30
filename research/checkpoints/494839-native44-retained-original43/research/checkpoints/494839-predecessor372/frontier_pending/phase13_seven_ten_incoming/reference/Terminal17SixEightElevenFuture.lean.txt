import P196.W20ScalarT240.Terminal13LowSevenNine

/-! The actual phase17 prefix [10,7,6,8,11] has three correlated returns.
All four phase17..20 suffix bits remain actual and separate. The accepted
phase21 profile supplies the later four actual suffixes and rows. -/
namespace W20ScalarT240.Terminal17SixEightElevenFuture
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row18 (a : Fin 2) : List Nat :=
  (step 17 [10,7,6,8,11] a.val).take 5
def row19 (a b : Fin 2) : List Nat :=
  (step 18 (row18 a) b.val).take 5
def row20 (a b c : Fin 2) : List Nat :=
  (step 19 (row19 a b) c.val).take 5
def row21 (a b c d : Fin 2) : List Nat :=
  (step 20 (row20 a b c) d.val).take 4

theorem eleven_trace : ∀ a b c d : Fin 2,
    row18 a=[1,15,12,17,2+a.val] ∧
    row19 a b=[6,7,9,11,10+a.val] ∧
    row20 a b c=[12,15,9,3,1+2*a.val+c.val] ∧
    row21 a b c d=[9,5,13,4+2*a.val+c.val] := by
  decide +kernel

/-- a,c are the phase17/19 depth5 cuts; e,f,g are the phase21/22/23
depth4 cuts. The phase18,20,24 cuts remain in ActualProfile. -/
def LateProfile (a c e f g : Nat) (q22 q23 q24 q25 : List Nat) : Prop :=
  (a=0 ∧ c=0 ∧ e=0 ∧ f=0 ∧ g=0 ∧
    q22=[18,11,6,9] ∧ q23=[16,11,8,15] ∧
    q24=[14,3,18,10] ∧ q25=[8,12,10]) ∨
  (a=1 ∧ c=0 ∧ e=0 ∧ g=1 ∧
    q22=[18,11,6,13] ∧ q23=[16,11,8,10] ∧
    q24=[14,3,18,1] ∧ q25=[8,12,10]) ∨
  (a=1 ∧ c=1 ∧ e=0 ∧ g=1 ∧
    q22=[18,11,6,15] ∧ q23=[16,11,8,12] ∧
    q24=[14,3,18,5] ∧ q25=[8,12,14])

theorem reduced_select (a c e f g h : Nat) (ha : a≤1) (hc : c≤1)
    (q22 q23 q24 q25 : List Nat)
    (p : Terminal21ThirteenLowFourth.ReducedProfile
      (4+2*a+c) e f g h q22 q23 q24 q25) :
    LateProfile a c e f g q22 q23 q24 q25 := by
  rcases p.2.2.2 with p | p | p
  · rcases p with ⟨choices,gone,q23eq,q24eq,q25eq⟩
    rcases choices with ⟨value,_,_⟩ | ⟨value,ezero,q22eq⟩
    · omega
    · have aone : a=1 := by omega
      have czero : c=0 := by omega
      exact Or.inr (Or.inl ⟨aone,czero,ezero,gone,q22eq,q23eq,q24eq,q25eq⟩)
  · rcases p with ⟨choices,gone,q23eq,q24eq,q25eq⟩
    rcases choices with ⟨value,_,_⟩ | ⟨value,ezero,q22eq⟩
    · omega
    · have aone : a=1 := by omega
      have cone : c=1 := by omega
      exact Or.inr (Or.inr ⟨aone,cone,ezero,gone,q22eq,q23eq,q24eq,q25eq⟩)
  · rcases p with ⟨choices,gzero,q23eq,q24eq,q25eq⟩
    rcases choices with ⟨value,ezero,fzero,q22eq⟩ |
      ⟨value,_,_,_⟩ | ⟨value,_,_⟩
    · have azero : a=0 := by omega
      have czero : c=0 := by omega
      exact Or.inl ⟨azero,czero,ezero,fzero,gzero,q22eq,q23eq,q24eq,q25eq⟩
    · omega
    · omega

theorem late_profile_carry (a c e f g : Nat) (q22 q23 q24 q25 : List Nat)
    (p : LateProfile a c e f g q22 q23 q24 q25) : c≤a ∧ e=0 := by
  rcases p with p | p | p <;> omega

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤25) : base+t<240 := by omega

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [take_getD q n i hi] using value

private theorem bit_zero (a : Nat) (ha : a≤1) (hne : a≠1) : a=0 := by omega

structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (a b c d : Fin 2) : Prop where
  acut : a.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 5
  bcut : b.val=highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 5
  ccut : c.val=highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 5
  dcut : d.val=highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 5
  q17 : (rows.getD (base+17) []).take 5=[10,7,6,8,11]
  q18 : (rows.getD (base+18) []).take 5=[1,15,12,17,2+a.val]
  q19 : (rows.getD (base+19) []).take 5=[6,7,9,11,10+a.val]
  q20 : (rows.getD (base+20) []).take 5=[12,15,9,3,1+2*a.val+c.val]
  q21 : (rows.getD (base+21) []).take 4=[9,5,13,4+2*a.val+c.val]
  cut21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 3=0
  prior21 : Terminal21ThirteenLowFourth.ActualProfile rows base
  reduced21 : Terminal21ThirteenLowFourth.ActualReducedRows rows base
  selected : LateProfile a.val c.val
    (highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 4)
    (highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 4)
    (highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 4)
    ((rows.getD (base+22) []).take 4) ((rows.getD (base+23) []).take 4)
    ((rows.getD (base+24) []).take 4) ((rows.getD (base+25) []).take 3)

theorem caps_phase17_six_eight_eleven_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (q17 : (rows.getD (base+17) []).take 5=[10,7,6,8,11]) :
    ∃ a b c d : Fin 2, ActualProfile rows base a b c d := by
  obtain ⟨a,aa,e17⟩ := caps_forward_prefix width rows hc base hb
    17 (by decide) 5 (by decide) hw 5 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 5 := aa
  have q18 : (rows.getD (base+18) []).take 5=row18 a := by
    change (rows.getD (base+18) []).take 5=
      (step 17 ((rows.getD (base+17) []).take 5) a.val).take 5 at e17
    rw [q17] at e17
    exact e17
  obtain ⟨b,ba,e18⟩ := caps_forward_prefix width rows hc base hb
    18 (by decide) 5 (by decide) hw 5 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 5 := ba
  have q19 : (rows.getD (base+19) []).take 5=row19 a b := by
    change (rows.getD (base+19) []).take 5=
      (step 18 ((rows.getD (base+18) []).take 5) b.val).take 5 at e18
    rw [q18] at e18
    exact e18
  obtain ⟨c,ca,e19⟩ := caps_forward_prefix width rows hc base hb
    19 (by decide) 5 (by decide) hw 5 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 5 := ca
  have q20 : (rows.getD (base+20) []).take 5=row20 a b c := by
    change (rows.getD (base+20) []).take 5=
      (step 19 ((rows.getD (base+19) []).take 5) c.val).take 5 at e19
    rw [q19] at e19
    exact e19
  obtain ⟨d,da,e20⟩ := caps_forward_prefix width rows hc base hb
    20 (by decide) 5 (by decide) hw 4 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 5 := da
  have q21 : (rows.getD (base+21) []).take 4=row21 a b c d := by
    change (rows.getD (base+21) []).take 4=
      (step 20 ((rows.getD (base+20) []).take 5) d.val).take 4 at e20
    rw [q20] at e20
    exact e20
  have trace := eleven_trace a b c d
  have q18' := q18.trans trace.1
  have q19' := q19.trans trace.2.1
  have q20' := q20.trans trace.2.2.1
  have q21' := q21.trans trace.2.2.2
  have triple : (rows.getD (base+21) []).take 3=[9,5,13] := by
    have cropped : ((rows.getD (base+21) []).take 4).take 3=[9,5,13] :=
      congrArg (List.take 3) q21'
    simpa only [List.take_take] using cropped
  have ports21 := edge_ports width (base+21) _ _
    (actual_edge width rows hc (base+21) (phase_lt base 21 hb (by decide)))
  have cut21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 3=0 :=
    bit_zero _ (ports21.2.2.2.2.1 3)
      (fun h => Terminal21ThirteenHigh.caps_phase21_thirteen_high_excluded
        width rows hc base hb (Nat.le_trans (by decide) hw) triple h)
  have prior := Terminal21ThirteenLowFourth.caps_phase21_thirteen_low_fourth_profile
    width rows hc base hb (Nat.le_trans (by decide) hw) triple cut21
  have values := Terminal25TwoValues.caps_phase25_two_values width rows hc base hb
  have reduced : Terminal21ThirteenLowFourth.ActualReducedRows rows base :=
    Terminal21ThirteenLowFourth.profile_reduce _ _ _ _ _ _ _ _ _ prior.1
      (by simpa only [take_getD _ 3 2 (by decide)] using values)
  have value21 : (rows.getD (base+21) []).getD 3 0=4+2*a.val+c.val :=
    take_value _ _ 4 3 (by decide) q21'
  have reducedTyped := reduced
  change Terminal21ThirteenLowFourth.ReducedProfile
    ((rows.getD (base+21) []).getD 3 0)
    (highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 4)
    (highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 4)
    (highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 4)
    (highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 4)
    ((rows.getD (base+22) []).take 4) ((rows.getD (base+23) []).take 4)
    ((rows.getD (base+24) []).take 4) ((rows.getD (base+25) []).take 3) at reducedTyped
  rw [value21] at reducedTyped
  have selected := reduced_select a.val c.val _ _ _ _
    (Nat.le_of_lt_succ a.isLt) (Nat.le_of_lt_succ c.isLt) _ _ _ _ reducedTyped
  exact ⟨a,b,c,d,acut,bcut,ccut,dcut,q17,q18',q19',q20',q21',cut21,prior,reduced,selected⟩

theorem caps_phase17_six_eight_eleven_carry
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (q17 : (rows.getD (base+17) []).take 5=[10,7,6,8,11]) :
    highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 5≤
      highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 5 ∧
    highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 4=0 := by
  obtain ⟨a,b,c,d,p⟩ :=
    caps_phase17_six_eight_eleven_profile width rows hc base hb hw q17
  simpa only [p.acut,p.ccut] using late_profile_carry _ _ _ _ _ _ _ _ _ p.selected

theorem caps_low11_phase13_seven_nine_selected
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=9) :
    LateProfile
      (highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 5)
      (highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 5)
      (highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 4)
      (highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 4)
      (highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 4)
      ((rows.getD (base+22) []).take 4) ((rows.getD (base+23) []).take 4)
      ((rows.getD (base+24) []).take 4) ((rows.getD (base+25) []).take 3) := by
  have hw := Terminal11LowWidthBoundary.caps_low11_width_six width rows hc base hb k11 hentry
  obtain ⟨d13,_d13cut,_h13,_h14,_h15,_h17,_q13,_q14,_q15,_q16,q17⟩ :=
    Terminal13LowSevenNine.caps_low11_phase13_seven_nine_future
      width rows hc base hb k11 hentry hfifth hsixth
  obtain ⟨a,b,c,d,p⟩ := caps_phase17_six_eight_eleven_profile
    width rows hc base hb (Nat.le_trans (by decide) hw) q17
  simpa only [p.acut,p.ccut] using p.selected

#print axioms eleven_trace
#print axioms reduced_select
#print axioms late_profile_carry
#print axioms caps_phase17_six_eight_eleven_profile
#print axioms caps_phase17_six_eight_eleven_carry
#print axioms caps_low11_phase13_seven_nine_selected
end W20ScalarT240.Terminal17SixEightElevenFuture
