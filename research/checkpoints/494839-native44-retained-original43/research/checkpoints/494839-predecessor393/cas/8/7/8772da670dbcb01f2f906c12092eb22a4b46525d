import P196.W20ScalarT240.Terminal13LowFourthAlgebra
import P196.W20ScalarT240.Terminal15LowFourthClosed
import P196.W20ScalarT240.Terminal11ZeroFiveFourthActual

namespace W20ScalarT240.Terminal13LowFourth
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

private theorem row_length (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    (rows.getD t []).length=width :=
  (edge_ports width t _ _ (actual_edge width rows hc t ht)).1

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

private theorem take_four_from_triple (q : List Nat) (hq : 4≤q.length) :
    q.take 4=q.take 3 ++ [q.getD 3 0] := by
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
        | cons w ws => rfl

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

theorem caps_phase13_low_fourth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 4≤width) (k : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k.val]) :
    ∃ j : Fin 2, ∃ v : Fin 19, ∃ c d : Fin 2,
      v.val=(rows.getD (base+13) []).getD 3 0 ∧
      c.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4 ∧
      d.val=highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 4 ∧
      highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 3=1-j.val ∧
      highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 3=
        (((rows.getD (base+14) []).take 4).getD 3 0+d.val)/10 ∧
      (rows.getD (base+13) []).take 4=[8,6,1+5*j.val,v.val] ∧
      Profile j.val v.val c.val d.val
        ((rows.getD (base+14) []).take 4) ((rows.getD (base+15) []).take 4) := by
  obtain ⟨r,c3,_d3,_rr,c3act,_d3act,q13triple,p13,q15triple,_h15⟩ :=
    Terminal11ZeroFiveFourth.caps_phase13_low_profile width rows hc base hb k hentry
  have choice : ∃ j : Fin 2,r.val=1+5*j.val ∧ c3.val=1-j.val := by
    rcases p13 with low | high
    · exact ⟨0,low.1,low.2.1⟩
    · exact ⟨1,high.1,high.2.1⟩
  obtain ⟨j,rj,cj⟩ := choice
  have h13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 3=1-j.val :=
    c3act.symm.trans cj
  have len13 := row_length width rows hc (base+13) (by omega)
  have len14 := row_length width rows hc (base+14) (by omega)
  let v := (rows.getD (base+13) []).getD 3 0
  have q13 : (rows.getD (base+13) []).take 4=[8,6,1+5*j.val,v] := by
    rw [take_four_from_triple _ (by rw [len13]; exact hw),q13triple,rj]
    rfl
  have ports13 := edge_ports width (base+13) _ _
    (actual_edge width rows hc (base+13) (by omega))
  have vb : v≤18 := ports13.2.2.1 v (List.mem_of_mem_take (by rw [q13]; simp))
  let V : Fin 19 := ⟨v,by omega⟩
  obtain ⟨c,ca,e13⟩ := caps_forward_prefix width rows hc base hb
    13 (by decide) 4 (by decide) hw 4 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4 := ca
  have q14 : (rows.getD (base+14) []).take 4=row14 j V c := by
    change (rows.getD (base+14) []).take 4=
      (step 13 ((rows.getD (base+13) []).take 4) c.val).take 4 at e13
    simpa only [q13,row14] using e13
  obtain ⟨d,da,e14⟩ := caps_forward_prefix width rows hc base hb
    14 (by decide) 4 (by decide) hw 4 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 4 := da
  have q15 : (rows.getD (base+15) []).take 4=row15 j V c d := by
    change (rows.getD (base+15) []).take 4=
      (step 14 ((rows.getD (base+14) []).take 4) d.val).take 4 at e14
    simpa only [q14,row15] using e14
  have rec13 := highCarryAt_eq (rows.getD (base+13) [])
    (scalarCarry (base+13)) 3 (by rw [len13]; omega)
  rw [←ccut] at rec13
  have gate13 : (V.val+c.val)/10=1-j.val := rec13.symm.trans h13
  have hp : (rows.getD (base+15) []).take 2=[8,11] := by
    have h := congrArg (fun q : List Nat => q.take 2) q15triple
    simpa only [List.take_take] using h
  have allowed := Terminal15LowFourthClosed.caps_phase15_low_fourth_refined
    width rows hc base hb hw hp
  have fourth_eq : (row15 j V c d).getD 3 0=(rows.getD (base+15) []).getD 3 0 := by
    rw [←q15,take_getD _ 4 3 (by decide)]
  rw [←fourth_eq] at allowed
  have result := certificate j V c d gate13 allowed
  have rec14 := highCarryAt_eq (rows.getD (base+14) [])
    (scalarCarry (base+14)) 3 (by rw [len14]; omega)
  rw [←dcut] at rec14
  refine ⟨j,V,c,d,rfl,ccut,dcut,h13,?_,q13,?_⟩
  · rw [take_getD _ 4 3 (by decide)]
    exact rec14
  · simpa only [q14,q15] using result

theorem caps_phase15_low11_fourth
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 4≤width) (k : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k.val]) :
    (rows.getD (base+15) []).getD 3 0=10 ∨
    (rows.getD (base+15) []).getD 3 0=11 := by
  obtain ⟨j,v,c,d,_vv,_ca,_da,_h13,_h14,_q13,p⟩ :=
    caps_phase13_low_fourth_profile width rows hc base hb hw k hentry
  have selected := profile_fifteen_fourth j.val v.val c.val d.val _ _ p
  simpa only [take_getD _ 4 3 (by decide)] using selected

theorem caps_phase15_low11_future
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 4≤width) (k : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k.val]) :
    highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 4=1 ∧
    (((rows.getD (base+15) []).take 4=[8,11,6,10] ∧
      (rows.getD (base+16) []).take 4=[17,2,14,1] ∧
      (rows.getD (base+17) []).take 3=[10,7,6] ∧
      highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 3=0) ∨
     ((rows.getD (base+15) []).take 4=[8,11,6,11] ∧
      (rows.getD (base+16) []).take 4=[17,2,14,3] ∧
      (rows.getD (base+17) []).take 3=[10,7,8] ∧
      highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 3=1)) := by
  have selected := caps_phase15_low11_fourth width rows hc base hb hw k hentry
  obtain ⟨_r,_c3,_d3,_rr,_ca,_da,_q13,_p13,q15triple,_h15⟩ :=
    Terminal11ZeroFiveFourth.caps_phase13_low_profile width rows hc base hb k hentry
  have hp : (rows.getD (base+15) []).take 2=[8,11] := by
    have h := congrArg (fun q : List Nat => q.take 2) q15triple
    simpa only [List.take_take] using h
  obtain ⟨w,e,f,g,ww,ea,_fa,ga,q15,p⟩ :=
    Terminal15LowFourth.caps_phase15_low_fourth_profile width rows hc base hb hw hp
  have wt : w.val=10 ∨ w.val=11 := by omega
  rcases p with p | p | p | p | p | p
  · omega
  · omega
  · rcases p with ⟨w10,e1,g0,q16,q17⟩
    exact ⟨ea.symm.trans e1,Or.inl
      ⟨by simpa only [w10] using q15,q16,q17,ga.symm.trans g0⟩⟩
  · omega
  · rcases p with ⟨w11,e1,g1,q16,q17⟩
    exact ⟨ea.symm.trans e1,Or.inr
      ⟨by simpa only [w11] using q15,q16,q17,ga.symm.trans g1⟩⟩
  · omega

#print axioms caps_phase13_low_fourth_profile
#print axioms caps_phase15_low11_fourth
#print axioms caps_phase15_low11_future
end W20ScalarT240.Terminal13LowFourth
