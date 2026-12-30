import P196.W20ScalarT240.Terminal21FifteenFourteen

namespace W20ScalarT240.Terminal21FifteenClosed
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row22 (x : Fin 19) (a : Fin 2) : List Nat :=
  (step 21 [9,5,15,9,x.val] a.val).take 5
def row23 (x : Fin 19) (a b : Fin 2) : List Nat :=
  (step 22 (row22 x a) b.val).take 5
def row24 (x : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 23 (row23 x a b) c.val).take 5
def row25 (x : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 24 (row24 x a b c) d.val).take 4

def TailProfile (d : Nat) (q24 q25 : List Nat) : Prop :=
  (q24=[14,3,9,5,0] ∧ q25=[8,12,14,5]) ∨
  (q24=[14,3,9,5,1] ∧ q25=[8,12,14,6]) ∨
  (q24=[14,3,9,5,9] ∧ q25=[8,12,14,14+d])

private instance (d : Nat) (q24 q25 : List Nat) :
    Decidable (TailProfile d q24 q25) := by
  unfold TailProfile
  infer_instance

def TailGate (x : Fin 19) (a b c d : Fin 2) : Prop :=
  (x.val+a.val)/10=1 →
  ((row23 x a b).getD 4 0+c.val)/10=1 →
  TailProfile d.val (row24 x a b c) (row25 x a b c d)

private instance (x : Fin 19) (a b c d : Fin 2) :
    Decidable (TailGate x a b c d) := by
  unfold TailGate
  infer_instance

/-- The complementary fourth9 branch retains four separate actual fifth cuts. -/
theorem tail_certificate : ∀ x : Fin 19, ∀ a b c d : Fin 2,
    TailGate x a b c d := by
  decide +kernel

private theorem nine_selected (a b c d : Nat)
    (q22 q23 q24 q25 : List Nat)
    (p : Terminal21FifteenFourth.Profile 9 a b c d q22 q23 q24 q25) :
    a=1 ∧ c=1 ∧ q25=[8,12,14] := by
  rcases p.2.2.2 with p | p | p | p | p
  · obtain ⟨_,ha,hc,_,_,_,h25⟩ := p
    exact ⟨ha,hc,h25⟩
  · omega
  · omega
  · omega
  · omega

private theorem profile_two_fourths (v a b c d : Nat)
    (q22 q23 q24 q25 : List Nat)
    (p : Terminal21FifteenFourth.Profile v a b c d q22 q23 q24 q25)
    (target : q25.getD 2 0=10 ∨ q25.getD 2 0=14) : v=9 ∨ v=14 := by
  rcases p.2.2.2 with p | p | p | p | p
  · exact Or.inl p.1
  · obtain ⟨_,_,_,_,_,h25⟩ := p
    have value : q25.getD 2 0=15+c :=
      congrArg (fun q : List Nat => q.getD 2 0) h25
    omega
  · exact Or.inr p.1
  · exact Or.inr p.1
  · exact Or.inr p.1

private theorem tail_choices (d : Nat) (q24 q25 : List Nat)
    (hd : d≤1) (p : TailProfile d q24 q25) :
    q25.getD 3 0=5 ∨ q25.getD 3 0=6 ∨
    q25.getD 3 0=14 ∨ q25.getD 3 0=15 := by
  rcases p with p | p | p
  · have value : q25.getD 3 0=5 :=
      congrArg (fun q : List Nat => q.getD 3 0) p.2
    exact Or.inl value
  · have value : q25.getD 3 0=6 :=
      congrArg (fun q : List Nat => q.getD 3 0) p.2
    exact Or.inr (Or.inl value)
  · have value : q25.getD 3 0=14+d :=
      congrArg (fun q : List Nat => q.getD 3 0) p.2
    omega

private theorem fourteen_selected (x a c d h : Nat)
    (q26 q27 q28 q29 : List Nat)
    (p : Terminal25OtherFourth.Profile 14 x a c d h q26 q27 q28 q29)
    (hx : x=5 ∨ x=6 ∨ x=14 ∨ x=15) : x=15 ∧ a=1 := by
  rcases p with p | p
  · rcases p.2.2 with p | p | p | p | p | p <;> omega
  · omega

private theorem tail_selected (d : Nat) (q24 q25 : List Nat)
    (p : TailProfile d q24 q25) (h : q25.getD 3 0=15) :
    d=1 ∧ q24=[14,3,9,5,9] := by
  rcases p with p | p | p
  · have value : q25.getD 3 0=5 :=
      congrArg (fun q : List Nat => q.getD 3 0) p.2
    omega
  · have value : q25.getD 3 0=6 :=
      congrArg (fun q : List Nat => q.getD 3 0) p.2
    omega
  · have value : q25.getD 3 0=14+d :=
      congrArg (fun q : List Nat => q.getD 3 0) p.2
    exact ⟨by omega,p.1⟩

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem take_succ_getD (q : List Nat) (n : Nat) (hn : n<q.length) :
    q.take (n+1)=q.take n ++ [q.getD n 0] := by
  induction q generalizing n with
  | nil => simp at hn
  | cons z zs ih =>
    cases n with
    | zero => rfl
    | succ n =>
      exact congrArg (fun p : List Nat => z::p)
        (ih n (by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hn))

private theorem moving_phases (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) :
    (base+24)-1=base+23 ∧ (base+23+1)%240=base+24 ∧
    (base+24+1)%240=base+25 ∧ base+23<240 ∧ base+24<240 ∧
    clock ((base+24)-1)=0 ∧ advance ((base+24)-1)≠1 ∧
    clock (base+24)=1 ∧ advance (base+24)=1 := by
  rcases hb with rfl | rfl | rfl <;> decide

private theorem moving_exit
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (fixed24 : (rows.getD (base+24) []).take 5=[14,3,9,5,9])
    (h24 : highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 5=1)
    (h25 : highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 4=1) :
    False := by
  obtain ⟨prev,next23,next24,lt23,lt24,clockA,advanceA,clockB,advanceB⟩ :=
    moving_phases base hb
  have edgeA0 := actual_edge width rows hc (base+23) lt23
  have edgeA : edgeB width ((base+24)-1) (rows.getD (base+23) [])
      (rows.getD (base+24) [])=true := by
    simpa only [prev,next23] using edgeA0
  have edgeB0 := actual_edge width rows hc (base+24) lt24
  have edgeB' : edgeB width (base+24) (rows.getD (base+24) [])
      (rows.getD (base+25) [])=true := by
    simpa only [next24] using edgeB0
  have low : lowCarryAt (rows.getD (base+24) [])
      (leftLow (base+24) (cut (base+24))) 5=0 := by
    change (norm ((rows.getD (base+24) []).take 5)
      (leftLow (base+24) (cut (base+24)))).2=0
    rw [fixed24]
    exact Terminal21FifteenFourteen.fifth_low_exit _ (leftLow_le_one _ _)
  have value24 : (rows.getD (base+24) []).getD 4 0=9 :=
    take_value _ _ 5 4 (by decide) fixed24
  have ports24 := edge_ports width (base+24) _ _ edgeB'
  have previous : highDigitAt (rows.getD (base+24) []) (scalarCarry (base+24)) 4=0 := by
    rw [highDigitAt_eq _ _ 4 (by rw [ports24.1]; omega)]
    change ((rows.getD (base+24) []).getD 4 0+
      highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 5)%10=0
    rw [value24,h24]
  have nextCut : highCarryAt (rows.getD (base+25) [])
      (scalarCarry ((base+24+1)%240)) (5-1)=1 := by
    simpa only [next24] using h25
  exact MovingColumnTrap.moving_no_trap width (base+24)
    (rows.getD (base+23) []) (rows.getD (base+24) []) (rows.getD (base+25) [])
    edgeA edgeB' clockA advanceA clockB advanceB
    5 (by decide) hw low h24 nextCut previous

theorem caps_phase21_95159_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (hentry : (rows.getD (base+21) []).take 4=[9,5,15,9]) : False := by
  have q21three : (rows.getD (base+21) []).take 3=[9,5,15] := by
    have h := congrArg (fun q : List Nat => q.take 3) hentry
    simpa only [List.take_take] using h
  have value21 : (rows.getD (base+21) []).getD 3 0=9 :=
    take_value _ _ 4 3 (by decide) hentry
  have prior := Terminal21FifteenFourth.caps_phase21_fifteen_fourth_profile
    width rows hc base hb (Nat.le_trans (by decide) hw) q21three
  have p := prior.1
  rw [value21] at p
  obtain ⟨cut21,cut23,old25⟩ := nine_selected _ _ _ _ _ _ _ _ p
  have ports21 := edge_ports width (base+21) _ _
    (actual_edge width rows hc (base+21) (by omega))
  let x0 := (rows.getD (base+21) []).getD 4 0
  have q21five : (rows.getD (base+21) []).take 5=[9,5,15,9,x0] := by
    rw [take_succ_getD _ 4 (by rw [ports21.1]; omega),hentry]
    rfl
  have xb : x0≤18 := ports21.2.2.1 x0
    (List.mem_of_mem_take (by rw [q21five]; simp))
  let X : Fin 19 := ⟨x0,Nat.lt_succ_of_le xb⟩
  obtain ⟨a,aa,e21⟩ := caps_forward_prefix width rows hc base hb
    21 (by decide) 5 (by decide) hw 5 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+21) [])
      (scalarCarry (base+21)) 5 := aa
  have q22 : (rows.getD (base+22) []).take 5=row22 X a := by
    change (rows.getD (base+22) []).take 5=
      (step 21 ((rows.getD (base+21) []).take 5) a.val).take 5 at e21
    simpa only [q21five,row22] using e21
  obtain ⟨b,ba,e22⟩ := caps_forward_prefix width rows hc base hb
    22 (by decide) 5 (by decide) hw 5 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+22) [])
      (scalarCarry (base+22)) 5 := ba
  have q23 : (rows.getD (base+23) []).take 5=row23 X a b := by
    change (rows.getD (base+23) []).take 5=
      (step 22 ((rows.getD (base+22) []).take 5) b.val).take 5 at e22
    simpa only [q22,row23] using e22
  obtain ⟨c,ca,e23⟩ := caps_forward_prefix width rows hc base hb
    23 (by decide) 5 (by decide) hw 5 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+23) [])
      (scalarCarry (base+23)) 5 := ca
  have q24 : (rows.getD (base+24) []).take 5=row24 X a b c := by
    change (rows.getD (base+24) []).take 5=
      (step 23 ((rows.getD (base+23) []).take 5) c.val).take 5 at e23
    simpa only [q23,row24] using e23
  obtain ⟨d,da,e24⟩ := caps_forward_prefix width rows hc base hb
    24 (by decide) 5 (by decide) hw 4 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+24) [])
      (scalarCarry (base+24)) 5 := da
  have q25 : (rows.getD (base+25) []).take 4=row25 X a b c d := by
    change (rows.getD (base+25) []).take 4=
      (step 24 ((rows.getD (base+24) []).take 5) d.val).take 4 at e24
    simpa only [q24,row25] using e24
  have rec21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 4=
      ((rows.getD (base+21) []).getD 4 0+
        highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 5)/10 :=
    highCarryAt_eq _ _ 4 (by rw [ports21.1]; omega)
  rw [←acut] at rec21
  have gate21 : (X.val+a.val)/10=1 := rec21.symm.trans cut21
  have value23 : (rows.getD (base+23) []).getD 4 0=(row23 X a b).getD 4 0 :=
    take_value _ _ 5 4 (by decide) q23
  have len23 := (edge_ports width (base+23) _ _
    (actual_edge width rows hc (base+23) (by omega))).1
  have rec23 : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 4=
      ((rows.getD (base+23) []).getD 4 0+
        highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 5)/10 :=
    highCarryAt_eq _ _ 4 (by rw [len23]; omega)
  rw [value23,←ccut] at rec23
  have gate23 : ((row23 X a b).getD 4 0+c.val)/10=1 := rec23.symm.trans cut23
  have tail : TailProfile d.val ((rows.getD (base+24) []).take 5)
      ((rows.getD (base+25) []).take 4) := by
    rw [q24,q25]
    exact tail_certificate X a b c d gate21 gate23
  have db : d.val≤1 := Nat.le_of_lt_succ d.isLt
  have choices25 : (rows.getD (base+25) []).getD 3 0=5 ∨
      (rows.getD (base+25) []).getD 3 0=6 ∨
      (rows.getD (base+25) []).getD 3 0=14 ∨
      (rows.getD (base+25) []).getD 3 0=15 := by
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,↓reduceIte] using
      (tail_choices d.val _ _ db tail)
  have p25 := Terminal25OtherFourth.caps_phase25_fourteen_profile
    width rows hc base hb (Nat.le_trans (by decide) hw) old25
  obtain ⟨v15,h25⟩ := fourteen_selected _ _ _ _ _ _ _ _ _ p25 choices25
  have short15 : ((rows.getD (base+25) []).take 4).getD 3 0=15 := by
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,↓reduceIte] using v15
  obtain ⟨d1,fixed24⟩ := tail_selected d.val _ _ tail short15
  have h24 : highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 5=1 :=
    dcut.symm.trans d1
  exact moving_exit width rows hc base hb hw fixed24 h24 h25

/-- The complete actual phase21 third15 route is excluded at width5. -/
theorem caps_phase21_fifteen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (hentry : (rows.getD (base+21) []).take 3=[9,5,15]) : False := by
  have prior := Terminal21FifteenFourth.caps_phase21_fifteen_fourth_profile
    width rows hc base hb (Nat.le_trans (by decide) hw) hentry
  have target := Terminal25TwoValues.caps_phase25_two_values width rows hc base hb
  have target' : ((rows.getD (base+25) []).take 3).getD 2 0=10 ∨
      ((rows.getD (base+25) []).take 3).getD 2 0=14 := by
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,↓reduceIte] using target
  have choices : (rows.getD (base+21) []).getD 3 0=9 ∨
      (rows.getD (base+21) []).getD 3 0=14 :=
    profile_two_fourths _ _ _ _ _ _ _ _ _ prior.1 target'
  have ports21 := edge_ports width (base+21) _ _
    (actual_edge width rows hc (base+21) (by omega))
  have q21four : (rows.getD (base+21) []).take 4=
      [9,5,15,(rows.getD (base+21) []).getD 3 0] := by
    rw [take_succ_getD _ 3 (by rw [ports21.1]; omega),hentry]
    rfl
  rcases choices with h | h
  · exact caps_phase21_95159_excluded width rows hc base hb hw
      (by simpa only [h] using q21four)
  · exact Terminal21FifteenFourteen.caps_phase21_951514_excluded
      width rows hc base hb hw (by simpa only [h] using q21four)

#print axioms tail_certificate
#print axioms caps_phase21_95159_excluded
#print axioms caps_phase21_fifteen_excluded
end W20ScalarT240.Terminal21FifteenClosed
