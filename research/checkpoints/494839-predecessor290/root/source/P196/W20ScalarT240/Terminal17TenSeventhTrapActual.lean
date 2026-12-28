import P196.W20ScalarT240.Terminal17TenSeventhTrapAlgebra
import P196.W20ScalarT240.Terminal17SixEightElevenTenElevenActual
import P196.W20ScalarT240.Terminal25TenFullActual
import P196.W20ScalarT240.MovingColumnDeadEnds

namespace W20ScalarT240.Terminal17TenSeventhTrap
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem phase_lt (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤25) : base+s<240 := by
  omega

private theorem caps_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤24) :
    edgeB width (base+s) (rows.getD (base+s) [])
      (rows.getD (base+(s+1)) [])=true := by
  have he := actual_edge width rows hc (base+s) (phase_lt base s hb (by omega))
  have next : (base+s+1)%240=base+(s+1) := by
    rw [Nat.mod_eq_of_lt (by have h := phase_lt base (s+1) hb (by omega); omega)]
    omega
  simpa only [next] using he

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

private theorem seven_cut (a c h : Nat) (q26 q27 q28 q29 : List Nat)
    (p : Terminal25TenFull.Profile 7 a c h q26 q27 q28 q29) : a=1 := by
  rcases p.2 with p | p | p | p | p | p
  · have impossible : (7 : Nat)=1 := p.1
    omega
  · have impossible : (7 : Nat)=3 := p.1
    omega
  · have impossible : (7 : Nat)=3 := p.1
    omega
  · have impossible : (7 : Nat)=5 := p.1
    omega
  · exact p.2.1
  · have impossible : (7 : Nat)=8 := p.1
    omega

private theorem caps_high25 (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160)
    (q25 : (rows.getD (base+25) []).take 4=[8,12,10,7]) :
    highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 4=1 := by
  have third : (rows.getD (base+25) []).getD 2 0=10 :=
    take_value _ _ 4 2 (by decide) q25
  have fourth : (rows.getD (base+25) []).getD 3 0=7 :=
    take_value _ _ 4 3 (by decide) q25
  have p := Terminal25TenFull.caps_phase25_ten_full_profile width rows hc base hb third
  unfold Terminal25TenFull.ActualProfile at p
  rw [fourth] at p
  exact seven_cut _ _ _ _ _ _ _ p

private theorem caps_high20_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (q19 : (rows.getD (base+19) []).take 7=[6,7,9,11,11,4,9])
    (q20 : (rows.getD (base+20) []).take 7=[12,15,9,3,3,10,9])
    (h19 : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 7=1)
    (h20 : highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 7=1)
    (h21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 6=1) :
    False := by
  have previous : base+20-1=base+19 := by omega
  have next : (base+20+1)%240=base+21 := by
    simpa only [Nat.add_assoc] using
      Nat.mod_eq_of_lt (phase_lt base 21 hb (by decide))
  have edge19 : edgeB width (base+20-1) (rows.getD (base+19) [])
      (rows.getD (base+20) [])=true := by
    rw [previous]
    exact caps_edge width rows hc base 19 hb (by decide)
  have edge20 := caps_edge width rows hc base 20 hb (by decide)
  have ports20 := edge_ports width (base+20) _ _ edge20
  have low19 : lowCarryAt (rows.getD (base+19) [])
      (leftLow (base+19) (cut (base+19))) 7=0 := by
    unfold lowCarryAt
    rw [q19]
    rcases hb with rfl | rfl | rfl <;> decide
  have low20 : lowCarryAt (rows.getD (base+20) [])
      (leftLow (base+20) (cut (base+20))) 7=1 := by
    unfold lowCarryAt
    rw [q20]
    rcases hb with rfl | rfl | rfl <;> decide
  have value20 : (rows.getD (base+20) []).getD 6 0=9 :=
    take_value _ _ 7 6 (by decide) q20
  have digit20 : highDigitAt (rows.getD (base+20) [])
      (scalarCarry (base+20)) 6=0 := by
    have eq := highDigitAt_eq (rows.getD (base+20) []) (scalarCarry (base+20)) 6
      (by rw [ports20.1]; exact Nat.lt_of_lt_of_le (by decide) hw)
    change highDigitAt (rows.getD (base+20) []) (scalarCarry (base+20)) 6=
      ((rows.getD (base+20) []).getD 6 0+
        highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 7)%10 at eq
    rw [value20,h20] at eq
    exact eq
  exact MovingColumnDeadEnds.moving_no_high_dead_end width (base+20)
    (rows.getD (base+19) []) (rows.getD (base+20) []) (rows.getD (base+21) [])
    edge19 edge20
    (by rw [previous]; rcases hb with rfl | rfl | rfl <;> decide)
    (by rw [previous]; rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    7 (by decide) hw
    (by simpa only [previous] using low19)
    (by simpa only [previous] using h19)
    low20 h20 (by simpa only [next] using h21) digit20

private theorem quotient_lower (n c : Nat) (hc : c≤1)
    (h : 1=(n+c)/10) : 9≤n := by omega

private theorem bit_one_of_ne_zero (n : Nat) (hn : n≤1) (hz : n≠0) : n=1 := by
  omega

/-- The original sixth10 branch cannot have seventh3, or seventh8 with
zero actual cut7. The two cases meet the same moving20 dead end. -/
theorem caps_phase17_ten_selected_seventh_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (q17 : (rows.getD (base+17) []).take 6=[10,7,6,8,11,10])
    (hcase : (rows.getD (base+17) []).getD 6 0=3 ∨
      ((rows.getD (base+17) []).getD 6 0=8 ∧
        highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 7=0)) :
    False := by
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤7) hw
  obtain ⟨_h17six,h19six,_h21five,h23five,_q21five,_q23five,_q24five,q25four⟩ :=
    Terminal17SixEightElevenTenEleven.caps_phase17_six_eight_eleven_ten_future
      width rows hc base hb hw6 q17
  have high25 := caps_high25 width rows hc base hb q25four
  have ports17 := edge_ports width (base+17) _ _
    (caps_edge width rows hc base 17 hb (by decide))
  have ports19 := edge_ports width (base+19) _ _
    (caps_edge width rows hc base 19 hb (by decide))
  have ports23 := edge_ports width (base+23) _ _
    (caps_edge width rows hc base 23 hb (by decide))
  have ports25 := edge_ports width (base+25) _ _
    (actual_edge width rows hc (base+25) (phase_lt base 25 hb (by decide)))
  let y := (rows.getD (base+17) []).getD 6 0
  have q17seven : (rows.getD (base+17) []).take 7=[10,7,6,8,11,10,y] := by
    calc
      _ = (rows.getD (base+17) []).take 6 ++ [y] :=
        take_succ_getD _ 6
          (by rw [ports17.1]; exact Nat.lt_of_lt_of_le (by decide) hw)
      _ = [10,7,6,8,11,10,y] := congrArg (fun p : List Nat => p ++ [y]) q17
  obtain ⟨a,aa,f17⟩ := caps_forward_prefix width rows hc base hb
    17 (by decide) 7 (by decide) hw 7 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 7 := aa
  have selected : y=3 ∨ (y=8 ∧ a.val=0) := by
    rcases hcase with h | ⟨h,ha⟩
    · exact Or.inl h
    · exact Or.inr ⟨h,acut.trans ha⟩
  have q18 : (rows.getD (base+18) []).take 7=row18 y a := by
    change (rows.getD (base+18) []).take 7=
      (step 17 ((rows.getD (base+17) []).take 7) a.val).take 7 at f17
    simpa only [q17seven,row18] using f17
  obtain ⟨b,ba,f18⟩ := caps_forward_prefix width rows hc base hb
    18 (by decide) 7 (by decide) hw 7 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 7 := ba
  have q19 : (rows.getD (base+19) []).take 7=row19 y a b := by
    change (rows.getD (base+19) []).take 7=
      (step 18 ((rows.getD (base+18) []).take 7) b.val).take 7 at f18
    simpa only [q18,row19] using f18
  obtain ⟨c,ca,f19⟩ := caps_forward_prefix width rows hc base hb
    19 (by decide) 7 (by decide) hw 7 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 7 := ca
  have q20 : (rows.getD (base+20) []).take 7=row20 y a b c := by
    change (rows.getD (base+20) []).take 7=
      (step 19 ((rows.getD (base+19) []).take 7) c.val).take 7 at f19
    simpa only [q19,row20] using f19
  obtain ⟨d,da,f20⟩ := caps_forward_prefix width rows hc base hb
    20 (by decide) 7 (by decide) hw 6 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 7 := da
  have q21 : (rows.getD (base+21) []).take 6=row21 y a b c d := by
    change (rows.getD (base+21) []).take 6=
      (step 20 ((rows.getD (base+20) []).take 7) d.val).take 6 at f20
    simpa only [q20,row21] using f20
  have value19 : (rows.getD (base+19) []).getD 6 0=(row19 y a b).getD 6 0 :=
    take_value _ _ 7 6 (by decide) q19
  have rec19 : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 6=
      ((rows.getD (base+19) []).getD 6 0+
        highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 7)/10 :=
    highCarryAt_eq _ _ 6
      (by rw [ports19.1]; exact Nat.lt_of_lt_of_le (by decide) hw)
  have gate19 : ((row19 y a b).getD 6 0+c.val)/10=1 := by
    rw [h19six,value19,←ccut] at rec19
    exact rec19.symm
  have tr := source_trace y a b c d selected gate19
  have q19literal : (rows.getD (base+19) []).take 7=[6,7,9,11,11,4,9] :=
    q19.trans tr.2.1
  have q20literal : (rows.getD (base+20) []).take 7=[12,15,9,3,3,10,9] :=
    q20.trans tr.2.2.1
  have q21literal : (rows.getD (base+21) []).take 6=[9,5,13,6,4,d.val] :=
    q21.trans tr.2.2.2
  obtain ⟨e,ea,f21⟩ := caps_forward_prefix width rows hc base hb
    21 (by decide) 6 (by decide) hw6 6 (by decide)
  have ecut : e.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 6 := ea
  have q22 : (rows.getD (base+22) []).take 6=row22 d e := by
    change (rows.getD (base+22) []).take 6=
      (step 21 ((rows.getD (base+21) []).take 6) e.val).take 6 at f21
    simpa only [q21literal,row22] using f21
  obtain ⟨f,fa,f22⟩ := caps_forward_prefix width rows hc base hb
    22 (by decide) 6 (by decide) hw6 6 (by decide)
  have fcut : f.val=highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 6 := fa
  have q23 : (rows.getD (base+23) []).take 6=row23 d e f := by
    change (rows.getD (base+23) []).take 6=
      (step 22 ((rows.getD (base+22) []).take 6) f.val).take 6 at f22
    simpa only [q22,row23] using f22
  obtain ⟨g,ga,f23⟩ := caps_forward_prefix width rows hc base hb
    23 (by decide) 6 (by decide) hw6 6 (by decide)
  have gcut : g.val=highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 6 := ga
  have q24 : (rows.getD (base+24) []).take 6=row24 d e f g := by
    change (rows.getD (base+24) []).take 6=
      (step 23 ((rows.getD (base+23) []).take 6) g.val).take 6 at f23
    simpa only [q23,row24] using f23
  obtain ⟨h,ha,f24⟩ := caps_forward_prefix width rows hc base hb
    24 (by decide) 6 (by decide) hw6 5 (by decide)
  have hcut : h.val=highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 6 := ha
  have q25 : (rows.getD (base+25) []).take 5=row25 d e f g h := by
    change (rows.getD (base+25) []).take 5=
      (step 24 ((rows.getD (base+24) []).take 6) h.val).take 5 at f24
    simpa only [q24,row25] using f24
  have value23 : (rows.getD (base+23) []).getD 5 0=(row23 d e f).getD 5 0 :=
    take_value _ _ 6 5 (by decide) q23
  have rec23 : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 5=
      ((rows.getD (base+23) []).getD 5 0+
        highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 6)/10 :=
    highCarryAt_eq _ _ 5
      (by rw [ports23.1]; exact Nat.lt_of_lt_of_le (by decide) hw6)
  have gate23 : ((row23 d e f).getD 5 0+g.val)/10=1 := by
    rw [h23five,value23,←gcut] at rec23
    exact rec23.symm
  have rec25 : highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 4=
      ((rows.getD (base+25) []).getD 4 0+
        highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 5)/10 :=
    highCarryAt_eq _ _ 4
      (by rw [ports25.1]; exact Nat.lt_of_lt_of_le (by decide) hw6)
  rw [high25] at rec25
  have lower25 : 9≤(rows.getD (base+25) []).getD 4 0 :=
    quotient_lower _ _ (ports25.2.2.2.2.1 5) rec25
  have value25 : (rows.getD (base+25) []).getD 4 0=(row25 d e f g h).getD 4 0 :=
    take_value _ _ 5 4 (by decide) q25
  have gate25 : 9≤(row25 d e f g h).getD 4 0 := by
    rw [←value25]
    exact lower25
  have forced := tail_forces_ones d e f g h gate23 gate25
  exact caps_high20_excluded width rows hc base hb hw q19literal q20literal
    (ccut.symm.trans tr.1) (dcut.symm.trans forced.1) (ecut.symm.trans forced.2)

theorem caps_phase17_ten_three_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (q17 : (rows.getD (base+17) []).take 7=[10,7,6,8,11,10,3]) : False := by
  have q17six : (rows.getD (base+17) []).take 6=[10,7,6,8,11,10] := by
    have crop := congrArg (List.take 6) q17
    simpa only [List.take_take] using crop
  have value17 : (rows.getD (base+17) []).getD 6 0=3 :=
    take_value _ _ 7 6 (by decide) q17
  exact caps_phase17_ten_selected_seventh_excluded width rows hc base hb hw q17six
    (Or.inl value17)

theorem caps_phase17_ten_eight_carry_one
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (q17 : (rows.getD (base+17) []).take 7=[10,7,6,8,11,10,8]) :
    highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 7=1 := by
  have q17six : (rows.getD (base+17) []).take 6=[10,7,6,8,11,10] := by
    have crop := congrArg (List.take 6) q17
    simpa only [List.take_take] using crop
  have value17 : (rows.getD (base+17) []).getD 6 0=8 :=
    take_value _ _ 7 6 (by decide) q17
  have ports17 := edge_ports width (base+17) _ _
    (caps_edge width rows hc base 17 hb (by decide))
  apply bit_one_of_ne_zero _ (ports17.2.2.2.2.1 7)
  intro zero
  exact caps_phase17_ten_selected_seventh_excluded width rows hc base hb hw q17six
    (Or.inr ⟨value17,zero⟩)

#print axioms caps_phase17_ten_selected_seventh_excluded
#print axioms caps_phase17_ten_three_excluded
#print axioms caps_phase17_ten_eight_carry_one
end W20ScalarT240.Terminal17TenSeventhTrap
