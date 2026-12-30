import P196.W20ScalarT240.Terminal29TripleFutureAlgebra
import P196.W20ScalarT240.Terminal29PairFutureActual
import P196.W20ScalarT240.Terminal33PairFutureActual

namespace W20ScalarT240.Terminal29TripleFuture
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private theorem phase_lt (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (t : Nat) (ht : t<80) : base+t<240 := by
  rcases hb with rfl | rfl | rfl <;> omega

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

private theorem take_three_from_pair (q : List Nat) (hq : 3≤q.length) :
    q.take 3=q.take 2 ++ [q.getD 2 0] := by
  cases q with
  | nil => simp at hq
  | cons x xs =>
    cases xs with
    | nil => simp at hq
    | cons y ys =>
      cases ys with
      | nil => simp at hq
      | cons z zs => rfl

private theorem third_of_take (q : List Nat) (x y z : Nat)
    (h : q.take 3=[x,y,z]) : q.getD 2 0=z := by
  have value : (q.take 3).getD 2 0=z :=
    congrArg (fun p : List Nat => p.getD 2 0) h
  rw [take_getD _ 3 2 (by decide)] at value
  exact value

theorem caps_phase29_triple_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    ∃ h : Fin 2, ∃ r : Fin 19, ∃ a b c d u v : Fin 2,
      h.val=highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 2 ∧
      r.val=(rows.getD (base+29) []).getD 2 0 ∧
      a.val=highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 3 ∧
      b.val=highCarryAt (rows.getD (base+30) []) (scalarCarry (base+30)) 3 ∧
      c.val=highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 3 ∧
      d.val=highCarryAt (rows.getD (base+32) []) (scalarCarry (base+32)) 3 ∧
      u.val=highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 2 ∧
      v.val=highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 2 ∧
      (rows.getD (base+29) []).take 3=[17,16-5*h.val,r.val] ∧
      RowsProfile h.val r.val a.val c.val
        ((rows.getD (base+30) []).take 3) ((rows.getD (base+31) []).take 3)
        ((rows.getD (base+32) []).take 3) ((rows.getD (base+33) []).take 2) ∧
      (rows.getD (base+33) []).take 2=[10,1+4*u.val+2*v.val] := by
  have hw : 3≤width := caps_width_three width rows hc
  obtain ⟨h,ha,cut31,pair29,_pair30,_pair31,_pair32⟩ :=
    Terminal29PairFuture.caps_phase29_forward_profile width rows hc base hb
  obtain ⟨u,v,ua,va,selected33,fixed33,_fixed34,_fixed35,_fixed36⟩ :=
    Terminal33PairFuture.caps_phase33_pair_profile width rows hc base hb
  have choice33 : PairChoice ((rows.getD (base+33) []).take 2) := by
    rcases selected33 with ⟨_one,u0,v0⟩ | ⟨_five,u1,v0⟩ |
      ⟨_three,u0,v1⟩ | ⟨_seven,u1,v1⟩
    · exact Or.inl (by simpa only [u0,v0] using fixed33)
    · exact Or.inr (Or.inr (Or.inl (by simpa only [u1,v0] using fixed33)))
    · exact Or.inr (Or.inl (by simpa only [u0,v1] using fixed33))
    · exact Or.inr (Or.inr (Or.inr (by simpa only [u1,v1] using fixed33)))
  have ports29 := edge_ports width (base+29) _ _
    (actual_edge width rows hc (base+29) (phase_lt base hb 29 (by decide)))
  let r := (rows.getD (base+29) []).getD 2 0
  have q29 : (rows.getD (base+29) []).take 3=[17,16-5*h.val,r] := by
    rw [take_three_from_pair _ (by rw [ports29.1]; exact hw),pair29]
    rfl
  have rb : r≤18 := ports29.2.2.1 r (List.mem_of_mem_take (by rw [q29]; simp))
  let R : Fin 19 := ⟨r,Nat.lt_succ_of_le rb⟩
  obtain ⟨a,aa,e29⟩ := caps_forward_prefix width rows hc base hb
    29 (by decide) 3 (by decide) hw 3 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+29) [])
      (scalarCarry (base+29)) 3 := aa
  have q30 : (rows.getD (base+30) []).take 3=row30 h R a := by
    change (rows.getD (base+30) []).take 3=
      (step 29 ((rows.getD (base+29) []).take 3) a.val).take 3 at e29
    simpa only [q29,row30] using e29
  obtain ⟨b,ba,e30⟩ := caps_forward_prefix width rows hc base hb
    30 (by decide) 3 (by decide) hw 3 (by decide)
  have q31 : (rows.getD (base+31) []).take 3=row31 h R a b := by
    change (rows.getD (base+31) []).take 3=
      (step 30 ((rows.getD (base+30) []).take 3) b.val).take 3 at e30
    simpa only [q30,row31] using e30
  obtain ⟨c,ca,e31⟩ := caps_forward_prefix width rows hc base hb
    31 (by decide) 3 (by decide) hw 3 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+31) [])
      (scalarCarry (base+31)) 3 := ca
  have q32 : (rows.getD (base+32) []).take 3=row32 h R a b c := by
    change (rows.getD (base+32) []).take 3=
      (step 31 ((rows.getD (base+31) []).take 3) c.val).take 3 at e31
    simpa only [q31,row32] using e31
  obtain ⟨d,da,e32⟩ := caps_forward_prefix width rows hc base hb
    32 (by decide) 3 (by decide) hw 2 (by decide)
  have q33 : (rows.getD (base+33) []).take 2=row33 h R a b c d := by
    change (rows.getD (base+33) []).take 2=
      (step 32 ((rows.getD (base+32) []).take 3) d.val).take 2 at e32
    simpa only [q32,row33] using e32
  have rec29 := highCarryAt_eq (rows.getD (base+29) [])
    (scalarCarry (base+29)) 2
    (by rw [ports29.1]; exact Nat.lt_of_lt_of_le (by decide : 2<3) hw)
  rw [←acut] at rec29
  have gate29 : (R.val+a.val)/10=h.val := rec29.symm.trans ha.symm
  have ports31 := edge_ports width (base+31) _ _
    (actual_edge width rows hc (base+31) (phase_lt base hb 31 (by decide)))
  have cell31 : (rows.getD (base+31) []).getD 2 0=(row31 h R a b).getD 2 0 := by
    have value := congrArg (fun p : List Nat => p.getD 2 0) q31
    dsimp only at value
    rw [take_getD _ 3 2 (by decide)] at value
    exact value
  have rec31 := highCarryAt_eq (rows.getD (base+31) [])
    (scalarCarry (base+31)) 2
    (by rw [ports31.1]; exact Nat.lt_of_lt_of_le (by decide : 2<3) hw)
  rw [cell31,←ccut] at rec31
  have gate31 : ((row31 h R a b).getD 2 0+c.val)/10=1 := rec31.symm.trans cut31
  have gate33 : PairChoice (row33 h R a b c d) := by
    rw [←q33]
    exact choice33
  have result := certificate h R a b c d gate29 gate31 gate33
  refine ⟨h,R,a,b,c,d,u,v,ha,rfl,aa,ba,ca,da,ua,va,q29,?_,fixed33⟩
  simpa only [←q30,←q31,←q32,←q33] using result

theorem caps_phase31_cut3_one
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 3=1 := by
  obtain ⟨_h,_r,_a,_b,_c,_d,_u,_v,_ha,_rr,_aa,_ba,ca,_da,_ua,_va,
    _q29,profile,_q33⟩ := caps_phase29_triple_profile width rows hc base hb
  exact ca.symm.trans profile.1

theorem caps_phase29_third_relative_cover
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    ∃ h : Fin 2,
      h.val=highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 2 ∧
      ((rows.getD (base+29) []).getD 2 0=10*h.val+2 ∨
       (rows.getD (base+29) []).getD 2 0=10*h.val+3 ∨
       (rows.getD (base+29) []).getD 2 0=10*h.val+6 ∨
       (rows.getD (base+29) []).getD 2 0=10*h.val+7 ∨
       (rows.getD (base+29) []).getD 2 0=10*h.val+8) := by
  obtain ⟨h,r,a,_b,c,_d,_u,_v,ha,rr,_aa,_ba,_ca,_da,_ua,_va,
    _q29,profile,_q33⟩ := caps_phase29_triple_profile width rows hc base hb
  refine ⟨h,ha,?_⟩
  simpa only [rr] using profile_relative_cover h.val r.val a.val c.val _ _ _ _ profile

theorem caps_phase31_third_cover
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (rows.getD (base+31) []).getD 2 0=9 ∨
    (rows.getD (base+31) []).getD 2 0=10 ∨
    (rows.getD (base+31) []).getD 2 0=11 ∨
    (rows.getD (base+31) []).getD 2 0=12 := by
  obtain ⟨_h,_r,_a,_b,_c,_d,_u,_v,_ha,_rr,_aa,_ba,_ca,_da,_ua,_va,
    _q29,profile,_q33⟩ := caps_phase29_triple_profile width rows hc base hb
  rcases profile.2.2 with p | p | p | p
  · exact Or.inl (third_of_take _ _ _ _ p.2.1)
  · exact Or.inr (Or.inl (third_of_take _ _ _ _ p.2.1))
  · exact Or.inr (Or.inr (Or.inl (third_of_take _ _ _ _ p.2.1)))
  · exact Or.inr (Or.inr (Or.inr (third_of_take _ _ _ _ p.2.1)))

theorem caps_phase32_third_cover
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (rows.getD (base+32) []).getD 2 0=0 ∨
    (rows.getD (base+32) []).getD 2 0=2 ∨
    (rows.getD (base+32) []).getD 2 0=4 ∨
    (rows.getD (base+32) []).getD 2 0=6 := by
  obtain ⟨_h,_r,_a,_b,_c,_d,_u,_v,_ha,_rr,_aa,_ba,_ca,_da,_ua,_va,
    _q29,profile,_q33⟩ := caps_phase29_triple_profile width rows hc base hb
  rcases profile.2.2 with p | p | p | p
  · exact Or.inl (third_of_take _ _ _ _ p.2.2.1)
  · exact Or.inr (Or.inl (third_of_take _ _ _ _ p.2.2.1))
  · exact Or.inr (Or.inr (Or.inl (third_of_take _ _ _ _ p.2.2.1)))
  · exact Or.inr (Or.inr (Or.inr (third_of_take _ _ _ _ p.2.2.1)))

theorem caps_phase32_cut2_zero
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    highCarryAt (rows.getD (base+32) []) (scalarCarry (base+32)) 2=0 := by
  have hw := caps_width_three width rows hc
  have cover := caps_phase32_third_cover width rows hc base hb
  have bound : (rows.getD (base+32) []).getD 2 0≤6 := by omega
  have ports := edge_ports width (base+32) _ _
    (actual_edge width rows hc (base+32) (phase_lt base hb 32 (by decide)))
  have bit := ports.2.2.2.2.1 3
  have rec32 := highCarryAt_eq (rows.getD (base+32) []) (scalarCarry (base+32)) 2
    (by rw [ports.1]; exact Nat.lt_of_lt_of_le (by decide : 2<3) hw)
  have zero : ((rows.getD (base+32) []).getD 2 0+
      highCarryAt (rows.getD (base+32) []) (scalarCarry (base+32)) 3)/10=0 := by omega
  exact rec32.trans zero

#print axioms caps_phase29_triple_profile
#print axioms caps_phase31_cut3_one
#print axioms caps_phase29_third_relative_cover
#print axioms caps_phase31_third_cover
#print axioms caps_phase32_third_cover
#print axioms caps_phase32_cut2_zero
end W20ScalarT240.Terminal29TripleFuture
