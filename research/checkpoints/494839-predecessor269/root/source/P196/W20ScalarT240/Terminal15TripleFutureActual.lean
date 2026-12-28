import P196.W20ScalarT240.Terminal15TripleFutureAlgebra
import P196.W20ScalarT240.Terminal17BackwardActual
import P196.W20ScalarT240.Terminal11SevenFutureActual
import P196.W20ScalarT240.ExceptionalHead

namespace W20ScalarT240.Terminal15TripleFuture
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_three (q : List Nat) (hq : 3≤q.length) :
    q.take 3=[headDigit q,q.getD 1 0,q.getD 2 0] := by
  cases q with
  | nil => simp at hq
  | cons x xs =>
    cases xs with
    | nil => simp at hq
    | cons y ys =>
      cases ys with
      | nil => simp at hq
      | cons z zs => rfl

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

private theorem caps_pair15
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    ∃ k : Fin 2,
      k.val=highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 2 ∧
      (rows.getD (base+15) []).take 2=[8,11+4*k.val] := by
  have hw := caps_width_three width rows hc
  have ports := edge_ports width (base+11) _ _
    (actual_edge width rows hc (base+11) (by omega))
  have head11 : headDigit (rows.getD (base+11) [])=1 := by
    have h := caps_head_bulk_except45 width rows hc (base+11) (by omega)
      (by rcases hb with rfl | rfl | rfl <;> decide)
    rcases hb with rfl | rfl | rfl <;> exact h
  let v := (rows.getD (base+11) []).getD 1 0
  let n := (rows.getD (base+11) []).getD 2 0
  have q11 : (rows.getD (base+11) []).take 3=[1,v,n] := by
    simpa only [head11] using take_three (rows.getD (base+11) [])
      (by rw [ports.1]; exact hw)
  have pair11 : (rows.getD (base+11) []).take 2=[1,v] := by
    have h := congrArg (fun q : List Nat => q.take 2) q11
    simpa only [List.take_take] using h
  have vb : v≤18 := ports.2.2.1 v (List.mem_of_mem_take (by rw [q11]; simp))
  have v7 := (Terminal11OneSevenOnly.caps_phase11_one_second_seven
    width rows hc base hb hw v vb pair11).1
  have entry11 : (rows.getD (base+11) []).take 3=[1,7,n] := by
    simpa only [v7] using q11
  obtain ⟨_nb,a,b,c,d,e,f,s,u,vv,w,z,_ab,_bb,_cb,_db,_eb,_fb,
    _aa,_ba,_ca,_da,ea,_fa,_trace,profile,_q12,_q13,_q14,q15,_q16,_q17⟩ :=
    Terminal11SevenFuture.caps_phase11_17_future_profile width rows hc base hb hw n entry11
  rcases profile with low | high
  · rcases low with ⟨_n,_c,e0,_u,_v,w11,_z⟩
    exact ⟨0,e0.symm.trans ea,by simpa only [w11] using q15⟩
  · rcases high with ⟨_n,_c,e1,_u,_v,w15,_z⟩
    exact ⟨1,e1.symm.trans ea,by simpa only [w15] using q15⟩

private theorem caps_pair17
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (rows.getD (base+17) []).take 2=[10,2] ∨
      (rows.getD (base+17) []).take 2=[10,7] := by
  obtain ⟨k,r,entry,profile,_common⟩ :=
    Terminal17Backward.caps_phase17_refined_triple width rows hc base hb
  have pair : (rows.getD (base+17) []).take 2=[10,k] := by
    have h := congrArg (fun q : List Nat => q.take 2) entry
    simpa only [List.take_take] using h
  rcases profile with ⟨k2,_⟩ | ⟨k7,_⟩
  · exact Or.inl (by simpa only [k2] using pair)
  · exact Or.inr (by simpa only [k7] using pair)

theorem caps_phase15_triple_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    ∃ k : Fin 2, ∃ r : Fin 19, ∃ a b : Fin 2,
      k.val=highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 2 ∧
      r.val=(rows.getD (base+15) []).getD 2 0 ∧
      a.val=highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 3 ∧
      b.val=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 3 ∧
      (rows.getD (base+15) []).take 3=[8,11+4*k.val,r.val] ∧
      TripleProfile k.val r.val a.val b.val
        ((rows.getD (base+16) []).take 3) ((rows.getD (base+17) []).take 2) := by
  have hw := caps_width_three width rows hc
  obtain ⟨k,ka,pair15⟩ := caps_pair15 width rows hc base hb
  have ports15 := edge_ports width (base+15) _ _
    (actual_edge width rows hc (base+15) (by omega))
  let r := (rows.getD (base+15) []).getD 2 0
  have q15 : (rows.getD (base+15) []).take 3=[8,11+4*k.val,r] := by
    rw [take_three_from_pair _ (by rw [ports15.1]; exact hw),pair15]
    rfl
  have rb : r≤18 := ports15.2.2.1 r (List.mem_of_mem_take (by rw [q15]; simp))
  let R : Fin 19 := ⟨r,by omega⟩
  obtain ⟨a,aa,e15⟩ := caps_forward_prefix width rows hc base hb
    15 (by decide) 3 (by decide) hw 3 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+15) [])
      (scalarCarry (base+15)) 3 := aa
  have q16 : (rows.getD (base+16) []).take 3=row16 k R a := by
    change (rows.getD (base+16) []).take 3=
      (step 15 ((rows.getD (base+15) []).take 3) a.val).take 3 at e15
    simpa only [q15,row16] using e15
  obtain ⟨b,ba,e16⟩ := caps_forward_prefix width rows hc base hb
    16 (by decide) 3 (by decide) hw 2 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+16) [])
      (scalarCarry (base+16)) 3 := ba
  have q17 : (rows.getD (base+17) []).take 2=row17 k R a b := by
    change (rows.getD (base+17) []).take 2=
      (step 16 ((rows.getD (base+16) []).take 3) b.val).take 2 at e16
    simpa only [q16,row17] using e16
  have rec15 := highCarryAt_eq (rows.getD (base+15) [])
    (scalarCarry (base+15)) 2 (by rw [ports15.1]; omega)
  rw [←acut] at rec15
  have gate15 : (R.val+a.val)/10=k.val := rec15.symm.trans ka.symm
  have gate17 := caps_pair17 width rows hc base hb
  rw [q17] at gate17
  have result := certificate k R a b gate15 gate17
  refine ⟨k,R,a,b,ka,rfl,acut,bcut,q15,?_⟩
  simpa only [q16,q17] using result

theorem caps_phase15_third_cover
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (rows.getD (base+15) []).getD 2 0=2 ∨
    (rows.getD (base+15) []).getD 2 0=6 ∨
    (rows.getD (base+15) []).getD 2 0=9 ∨
    (rows.getD (base+15) []).getD 2 0=12 ∨
    (rows.getD (base+15) []).getD 2 0=14 ∨
    (rows.getD (base+15) []).getD 2 0=16 := by
  obtain ⟨k,r,a,b,_ka,rr,_aa,_ba,_q15,h⟩ :=
    caps_phase15_triple_profile width rows hc base hb
  simpa only [rr] using profile_third_cover k.val r.val a.val b.val _ _ h

theorem caps_phase15_eleven_future
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hp : (rows.getD (base+15) []).take 2=[8,11]) :
    (rows.getD (base+17) []).take 2=[10,7] ∧
    (((rows.getD (base+15) []).getD 2 0=2 ∧
      highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 3=0) ∨
     ((rows.getD (base+15) []).getD 2 0=6 ∧
      highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 3=1)) := by
  obtain ⟨k,r,a,b,_ka,rr,aa,_ba,q15,h⟩ :=
    caps_phase15_triple_profile width rows hc base hb
  have pair : (rows.getD (base+15) []).take 2=[8,11+4*k.val] := by
    have q := congrArg (fun q : List Nat => q.take 2) q15
    simpa only [List.take_take] using q
  have equal : ([8,11+4*k.val] : List Nat)=[8,11] := pair.symm.trans hp
  have value := congrArg (fun q : List Nat => q.getD 1 0) equal
  change 11+4*k.val=11 at value
  have k0 : k.val=0 := by omega
  simpa only [rr,aa] using profile_low_pair k.val r.val a.val b.val _ _ h k0

theorem caps_phase11_zero_five_future
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (n : Nat) (hn : n=0 ∨ n=5)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,n]) :
    (rows.getD (base+17) []).take 2=[10,7] ∧
    (((rows.getD (base+15) []).getD 2 0=2 ∧
      highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 3=0) ∨
     ((rows.getD (base+15) []).getD 2 0=6 ∧
      highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 3=1)) := by
  have hw := caps_width_three width rows hc
  obtain ⟨_nb,a,b,c,d,e,f,s,u,v,w,z,_ab,_bb,_cb,_db,_eb,_fb,
    _aa,_ba,_ca,_da,_ea,_fa,_trace,profile,_q12,_q13,_q14,q15,_q16,_q17⟩ :=
    Terminal11SevenFuture.caps_phase11_17_future_profile width rows hc base hb hw n hentry
  have pair15 : (rows.getD (base+15) []).take 2=[8,11] := by
    rcases profile with low | high
    · rcases low with ⟨_n,_c,_e,_u,_v,w11,_z⟩
      simpa only [w11] using q15
    · rcases high.1 with one | six <;> omega
  exact caps_phase15_eleven_future width rows hc base hb pair15

#print axioms caps_phase15_triple_profile
#print axioms caps_phase15_third_cover
#print axioms caps_phase15_eleven_future
#print axioms caps_phase11_zero_five_future
end W20ScalarT240.Terminal15TripleFuture
