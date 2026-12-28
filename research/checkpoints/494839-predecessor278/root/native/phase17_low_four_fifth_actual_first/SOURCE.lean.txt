import P196.W20ScalarT240.Terminal17LowFourFifthAlgebra
import P196.W20ScalarT240.Terminal13LowFourthThreeExcluded
import P196.W20ScalarT240.Terminal21ThirteenHighActual
import P196.W20ScalarT240.MovingColumnDualTrap

/-! Original-caps continuation of the surviving phase17 fourth4 branch.
The same phase16 and phase17 words supply the moving dual entry. -/
namespace W20ScalarT240.Terminal17LowFourFifth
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

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

private theorem take_six_from_five (q : List Nat) (hq : 6≤q.length) :
    q.take 6=q.take 5 ++ [q.getD 5 0] := by
  cases q with
  | nil => simp at hq
  | cons a q =>
    cases q with
    | nil => simp at hq
    | cons b q =>
      cases q with
      | nil => simp at hq
      | cons c q =>
        cases q with
        | nil => simp at hq
        | cons d q =>
          cases q with
          | nil => simp at hq
          | cons e q =>
            cases q with
            | nil => simp at hq
            | cons f q => rfl

private theorem take_five_from_four (q : List Nat) (hq : 5≤q.length) :
    q.take 5=q.take 4 ++ [q.getD 4 0] := by
  cases q with
  | nil => simp at hq
  | cons x xs =>
    cases xs with
    | nil => simp at hq
    | cons y ys =>
      cases ys with
      | nil => simp at hq
      | cons z zs =>
        cases zs with
        | nil => simp at hq
        | cons w ws =>
          cases ws with
          | nil => simp at hq
          | cons v vs => rfl

private theorem retained_four (k v a b c d e : Nat)
    (q14 q15 q16 q17 : List Nat)
    (p : Terminal13LowFifth.Profile k v a b c d e q14 q15 q16 q17)
    (four : q17.getD 3 0=4) :
    (q16=[17,2,14,1,3] ∨ q16=[17,2,14,1,12]) ∧
    q17=[10,7,6,4] ∧ e=0 := by
  rcases p with p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p
  · rcases p with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    simp_all
  · rcases p with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    simp_all
  · rcases p with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    simp_all
  · rcases p with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    simp_all
  · rcases p with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    simp_all
  · rcases p with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    simp_all
  · rcases p with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    simp_all
  · rcases p with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    simp_all
  · rcases p with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    simp_all
  · rcases p with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    simp_all
  · rcases p with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    simp_all
  · rcases p with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    simp_all
  · rcases p with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    simp_all
  · rcases p with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    simp_all
  · rcases p with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    simp_all
  · rcases p with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    simp_all

private theorem caps_four_entry
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (four : (rows.getD (base+17) []).getD 3 0=4) :
    (((rows.getD (base+16) []).take 5=[17,2,14,1,3]) ∨
     ((rows.getD (base+16) []).take 5=[17,2,14,1,12])) ∧
    (rows.getD (base+17) []).take 4=[10,7,6,4] ∧
    highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 4=0 := by
  obtain ⟨k,v,a,b,c,d,e,_ka,_vv,_aa,_ba,_ca,_da,ea,_q13,p⟩ :=
    Terminal13LowFifth.caps_phase13_low_fifth_profile
      width rows hc base hb hw k11 hentry
  have four' : ((rows.getD (base+17) []).take 4).getD 3 0=4 := by
    rw [take_getD _ 4 3 (by decide)]
    exact four
  have selected := retained_four k.val v.val a.val b.val c.val d.val e.val
    _ _ _ _ p four'
  exact ⟨selected.1,selected.2.1,ea.symm.trans selected.2.2⟩

private theorem caps_four_extension
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (four : (rows.getD (base+17) []).getD 3 0=4) :
    ∃ j : Fin 2, ∃ v : Fin 19, ∃ a : Fin 2,
      a.val=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 6 ∧
      (rows.getD (base+16) []).take 6=[17,2,14,1,3+9*j.val,v.val] ∧
      (rows.getD (base+17) []).take 5=moving17 j v a ∧
      (rows.getD (base+17) []).take 4=[10,7,6,4] ∧
      highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 4=0 := by
  have earlier := caps_four_entry width rows hc base hb (by omega) k11 hentry four
  have choice : ∃ j : Fin 2,
      (rows.getD (base+16) []).take 5=[17,2,14,1,3+9*j.val] := by
    rcases earlier.1 with lo | hi
    · exact ⟨0,lo⟩
    · exact ⟨1,hi⟩
  obtain ⟨j,q16five⟩ := choice
  have ports16 := edge_ports width (base+16) _ _
    (actual_edge width rows hc (base+16) (by omega))
  let v := (rows.getD (base+16) []).getD 5 0
  have q16six : (rows.getD (base+16) []).take 6=[17,2,14,1,3+9*j.val,v] := by
    rw [take_six_from_five _ (by rw [ports16.1]; exact hw),q16five]
    rfl
  have vb : v≤18 := ports16.2.2.1 v
    (List.mem_of_mem_take (by rw [q16six]; simp))
  let V : Fin 19 := ⟨v,by omega⟩
  obtain ⟨a,aa,e16⟩ := caps_forward_prefix width rows hc base hb
    16 (by decide) 6 (by decide) hw 5 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 6 := aa
  have q17five : (rows.getD (base+17) []).take 5=moving17 j V a := by
    change (rows.getD (base+17) []).take 5=
      (step 16 ((rows.getD (base+16) []).take 6) a.val).take 5 at e16
    simpa only [q16six,moving17] using e16
  exact ⟨j,V,a,acut,q16six,q17five,earlier.2.1,earlier.2.2⟩

theorem caps_phase17_107642_inlet_zero
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (hentry : (rows.getD (base+17) []).take 5=[10,7,6,4,2]) :
    highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 5=0 := by
  obtain ⟨a,aa,e17⟩ := caps_forward_prefix width rows hc base hb
    17 (by decide) 5 (by decide) hw 5 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 5 := aa
  have q18 : (rows.getD (base+18) []).take 5=row18 2 a := by
    change (rows.getD (base+18) []).take 5=
      (step 17 ((rows.getD (base+17) []).take 5) a.val).take 5 at e17
    simpa only [hentry,row18] using e17
  obtain ⟨b,_ba,e18⟩ := caps_forward_prefix width rows hc base hb
    18 (by decide) 5 (by decide) hw 5 (by decide)
  have q19 : (rows.getD (base+19) []).take 5=row19 2 a b := by
    change (rows.getD (base+19) []).take 5=
      (step 18 ((rows.getD (base+18) []).take 5) b.val).take 5 at e18
    simpa only [q18,row19] using e18
  obtain ⟨c,_ca,e19⟩ := caps_forward_prefix width rows hc base hb
    19 (by decide) 5 (by decide) hw 5 (by decide)
  have q20 : (rows.getD (base+20) []).take 5=row20 2 a b c := by
    change (rows.getD (base+20) []).take 5=
      (step 19 ((rows.getD (base+19) []).take 5) c.val).take 5 at e19
    simpa only [q19,row20] using e19
  obtain ⟨d,_da,e20⟩ := caps_forward_prefix width rows hc base hb
    20 (by decide) 5 (by decide) hw 4 (by decide)
  have q21 : (rows.getD (base+21) []).take 4=row21 2 a b c d := by
    change (rows.getD (base+21) []).take 4=
      (step 20 ((rows.getD (base+20) []).take 5) d.val).take 4 at e20
    simpa only [q20,row21] using e20
  have azero : a.val=0 := by
    by_cases hz : a.val=0
    · exact hz
    · have aone : a.val=1 := by have ha := a.isLt; omega
      have ae : a=1 := Fin.ext aone
      have literal21 : (rows.getD (base+21) []).take 4=[9,5,13,10+c.val] := by
        rw [q21,ae]
        exact (two_high_trace b c d).2.2.2
      have triple21 : (rows.getD (base+21) []).take 3=[9,5,13] := by
        have h := congrArg (fun q : List Nat => q.take 3) literal21
        simpa only [List.take_take] using h
      have value21 : (rows.getD (base+21) []).getD 3 0=10+c.val := by
        have h : ((rows.getD (base+21) []).take 4).getD 3 0=10+c.val :=
          congrArg (fun q : List Nat => q.getD 3 0) literal21
        rw [take_getD _ 4 3 (by decide)] at h
        exact h
      have ports21 := edge_ports width (base+21) _ _
        (actual_edge width rows hc (base+21) (by omega))
      have recurrence := highCarryAt_eq (rows.getD (base+21) [])
        (scalarCarry (base+21)) 3 (by rw [ports21.1]; omega)
      change highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 3=
        ((rows.getD (base+21) []).getD 3 0+
          highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 4)/10 at recurrence
      have cb := c.isLt
      have bound := ports21.2.2.2.2.1 4
      rw [value21] at recurrence
      have high : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 3=1 := by omega
      exact False.elim (Terminal21ThirteenHigh.caps_phase21_thirteen_high_excluded
        width rows hc base hb (by omega) triple21 high)
  exact acut.symm.trans azero

theorem caps_low11_phase17_fourth_four_fifth_two_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (four : (rows.getD (base+17) []).getD 3 0=4)
    (two : (rows.getD (base+17) []).getD 4 0=2) : False := by
  have hw := Terminal11LowWidthBoundary.caps_low11_width_six width rows hc base hb k11 hentry
  obtain ⟨j,v,a,acut,q16,q17,q17four,_cut17⟩ :=
    caps_four_extension width rows hc base hb hw k11 hentry four
  have exactTwo : (moving17 j v a).getD 4 0=2 := by
    have h : ((rows.getD (base+17) []).take 5).getD 4 0=(moving17 j v a).getD 4 0 :=
      congrArg (fun q : List Nat => q.getD 4 0) q17
    rw [take_getD _ 5 4 (by decide)] at h
    exact h.symm.trans two
  obtain ⟨jone,vnine,azero⟩ := moving_two j v a exactTwo
  have literal16 : (rows.getD (base+16) []).take 6=[17,2,14,1,12,9] := by
    simpa only [jone,vnine] using q16
  have high16 : highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 6=0 :=
    acut.symm.trans azero
  have ports16 := edge_ports width (base+16) _ _
    (actual_edge width rows hc (base+16) (by omega))
  have ports17 := edge_ports width (base+17) _ _
    (actual_edge width rows hc (base+17) (by omega))
  have literal17 : (rows.getD (base+17) []).take 5=[10,7,6,4,2] := by
    simpa only [q17four,two] using
      take_five_from_four (rows.getD (base+17) []) (by rw [ports17.1]; omega)
  have high17 := caps_phase17_107642_inlet_zero width rows hc base hb (by omega) literal17
  have low16 : lowCarryAt (rows.getD (base+16) []) (leftLow (base+16) (cut (base+16))) 6=1 := by
    unfold lowCarryAt
    rw [literal16]
    rcases hb with rfl | rfl | rfl <;> decide
  have value16 : (rows.getD (base+16) []).getD 5 0=9 := by
    have h : ((rows.getD (base+16) []).take 6).getD 5 0=9 :=
      congrArg (fun q : List Nat => q.getD 5 0) literal16
    rw [take_getD _ 6 5 (by decide)] at h
    exact h
  have previous : highDigitAt (rows.getD (base+16) []) (scalarCarry (base+16)) 5=9 := by
    have h := highDigitAt_eq (rows.getD (base+16) []) (scalarCarry (base+16)) 5
      (by rw [ports16.1]; omega)
    change highDigitAt (rows.getD (base+16) []) (scalarCarry (base+16)) 5=
      ((rows.getD (base+16) []).getD 5 0+
        highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 6)%10 at h
    simpa only [value16,high16] using h
  have e15 : edgeB width (base+15) (rows.getD (base+15) []) (rows.getD (base+16) [])=true := by
    simpa only [show (base+15+1)%240=base+16 by omega] using
      actual_edge width rows hc (base+15) (by omega)
  have e16 : edgeB width (base+16) (rows.getD (base+16) []) (rows.getD (base+17) [])=true := by
    simpa only [show (base+16+1)%240=base+17 by omega] using
      actual_edge width rows hc (base+16) (by omega)
  exact MovingColumnDualTrap.moving_no_dual_trap width (base+16)
    (rows.getD (base+15) []) (rows.getD (base+16) []) (rows.getD (base+17) [])
    (by simpa only [show base+16-1=base+15 by omega] using e15) e16
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    6 (by decide) hw low16 high16
    (by simpa only [show (base+16+1)%240=base+17 by omega] using high17)
    previous

theorem caps_low11_phase17_fourth_four_fifth_range
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (four : (rows.getD (base+17) []).getD 3 0=4) :
    3≤(rows.getD (base+17) []).getD 4 0 ∧
    (rows.getD (base+17) []).getD 4 0≤9 := by
  have hw := Terminal11LowWidthBoundary.caps_low11_width_six width rows hc base hb k11 hentry
  obtain ⟨j,v,a,_acut,_q16,q17,_q17four,cut17⟩ :=
    caps_four_extension width rows hc base hb hw k11 hentry four
  have lower := moving_lower j v a
  have value : (rows.getD (base+17) []).getD 4 0=(moving17 j v a).getD 4 0 := by
    have h : ((rows.getD (base+17) []).take 5).getD 4 0=(moving17 j v a).getD 4 0 :=
      congrArg (fun q : List Nat => q.getD 4 0) q17
    rw [take_getD _ 5 4 (by decide)] at h
    exact h
  rw [←value] at lower
  have notTwo : (rows.getD (base+17) []).getD 4 0≠2 := by
    intro two
    exact caps_low11_phase17_fourth_four_fifth_two_excluded width rows hc base hb k11 hentry four two
  have ports17 := edge_ports width (base+17) _ _
    (actual_edge width rows hc (base+17) (by omega))
  have recurrence := highCarryAt_eq (rows.getD (base+17) [])
    (scalarCarry (base+17)) 4 (by rw [ports17.1]; omega)
  change highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 4=
    ((rows.getD (base+17) []).getD 4 0+
      highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 5)/10 at recurrence
  rw [cut17] at recurrence
  exact ⟨by omega,by omega⟩

#print axioms caps_phase17_107642_inlet_zero
#print axioms caps_low11_phase17_fourth_four_fifth_two_excluded
#print axioms caps_low11_phase17_fourth_four_fifth_range
end W20ScalarT240.Terminal17LowFourFifth
