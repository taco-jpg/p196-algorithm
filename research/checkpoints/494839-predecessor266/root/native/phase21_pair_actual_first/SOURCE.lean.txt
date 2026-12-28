import P196.W20ScalarT240.Terminal21PairFutureAlgebra
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.ActualPrefixForward
import P196.W20ScalarT240.ColumnNormalization

namespace W20ScalarT240.Terminal21PairFuture
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

private theorem take_head (q : List Nat) (n : Nat) (hn : 0<n) :
    headDigit (q.take n)=headDigit q := by
  cases n with
  | zero => omega
  | succ n => cases q <;> rfl

private theorem take_two (q : List Nat) (hq : 2≤q.length) :
    q.take 2=[headDigit q,q.getD 1 0] := by
  cases q with
  | nil => simp at hq
  | cons x xs =>
    cases xs with
    | nil => simp at hq
    | cons y ys => rfl

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem actual_heads
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    headDigit (rows.getD (base+21) [])=9 ∧
    headDigit (rows.getD (base+22) [])=18 ∧
    headDigit (rows.getD (base+24) [])=14 ∧
    headDigit (rows.getD (base+25) [])=8 := by
  have h21 := caps_head_bulk_except45 width rows hc (base+21) (by omega)
    (by rcases hb with rfl | rfl | rfl <;> decide)
  have h22 := caps_head_bulk_except45 width rows hc (base+22) (by omega)
    (by rcases hb with rfl | rfl | rfl <;> decide)
  have h24 := caps_head_bulk_except45 width rows hc (base+24) (by omega)
    (by rcases hb with rfl | rfl | rfl <;> decide)
  have h25 := caps_head_bulk_except45 width rows hc (base+25) (by omega)
    (by rcases hb with rfl | rfl | rfl <;> decide)
  rcases hb with rfl | rfl | rfl <;> exact ⟨h21,h22,h24,h25⟩

theorem caps_phase21_pair_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    ∃ a c : Fin 2,
      a.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 2 ∧
      c.val=highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 2 ∧
      (rows.getD (base+21) []).take 2=[9,1+4*a.val+2*c.val] ∧
      (rows.getD (base+22) []).take 2=[18,2+9*a.val+4*c.val] ∧
      (rows.getD (base+23) []).take 2=[16,11+4*c.val] ∧
      (rows.getD (base+24) []).take 2=[14,3+9*c.val] := by
  have hw : 2≤width := caps_width_two width rows hc
  have heads := actual_heads width rows hc base hb
  have ports := edge_ports width (base+21) _ _
    (actual_edge width rows hc (base+21) (by omega))
  let v : Nat := (rows.getD (base+21) []).getD 1 0
  have q21 : (rows.getD (base+21) []).take 2=[9,v] := by
    have pair := take_two (rows.getD (base+21) []) (by rw [ports.1]; exact hw)
    simpa only [heads.1] using pair
  have vb : v≤18 := ports.2.2.1 v (List.mem_of_mem_take (by rw [q21]; simp))
  let V : Fin 19 := ⟨v,by omega⟩
  obtain ⟨a,aa,e21⟩ := caps_forward_prefix width rows hc base hb
    21 (by decide) 2 (by decide) hw 2 (by decide)
  have q22 : (rows.getD (base+22) []).take 2=row22 V a := by
    change (rows.getD (base+22) []).take 2=
      (step 21 ((rows.getD (base+21) []).take 2) a.val).take 2 at e21
    simpa only [q21,row22] using e21
  obtain ⟨b,ba,e22⟩ := caps_forward_prefix width rows hc base hb
    22 (by decide) 2 (by decide) hw 2 (by decide)
  have q23 : (rows.getD (base+23) []).take 2=row23 V a b := by
    change (rows.getD (base+23) []).take 2=
      (step 22 ((rows.getD (base+22) []).take 2) b.val).take 2 at e22
    simpa only [q22,row23] using e22
  obtain ⟨c,ca,e23⟩ := caps_forward_prefix width rows hc base hb
    23 (by decide) 2 (by decide) hw 2 (by decide)
  have q24 : (rows.getD (base+24) []).take 2=row24 V a b c := by
    change (rows.getD (base+24) []).take 2=
      (step 23 ((rows.getD (base+23) []).take 2) c.val).take 2 at e23
    simpa only [q23,row24] using e23
  obtain ⟨d,da,e24⟩ := caps_forward_prefix width rows hc base hb
    24 (by decide) 2 (by decide) hw 1 (by decide)
  have q25 : (rows.getD (base+25) []).take 1=row25 V a b c d := by
    change (rows.getD (base+25) []).take 1=
      (step 24 ((rows.getD (base+24) []).take 2) d.val).take 1 at e24
    simpa only [q24,row25] using e24
  have eh22 := congrArg headDigit q22
  have eh24 := congrArg headDigit q24
  have eh25 := congrArg headDigit q25
  rw [take_head _ 2 (by decide)] at eh22 eh24
  rw [take_head _ 1 (by decide)] at eh25
  have result := certificate V a b c d
    (eh22.symm.trans heads.2.1) (eh24.symm.trans heads.2.2.1)
    (eh25.symm.trans heads.2.2.2)
  rcases result with ⟨formula,p22,p23,p24,_p25⟩
  change v=1+4*a.val+2*c.val at formula
  rw [formula] at q21
  exact ⟨a,c,aa,ca,q21,q22.trans p22,q23.trans p23,q24.trans p24⟩

theorem caps_phase21_second_formula
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (rows.getD (base+21) []).getD 1 0=
      1+4*highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 2+
        2*highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 2 := by
  obtain ⟨a,c,ac,cc,q21,_q22,_q23,_q24⟩ := caps_phase21_pair_profile width rows hc base hb
  have h := congrArg (fun q : List Nat => q.getD 1 0) q21
  dsimp only at h
  rw [take_getD _ 2 1 (by decide)] at h
  simpa only [ac,cc] using h

theorem caps_phase23_second_formula
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (rows.getD (base+23) []).getD 1 0=
      11+4*highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 2 := by
  obtain ⟨a,c,_ac,cc,_q21,_q22,q23,_q24⟩ := caps_phase21_pair_profile width rows hc base hb
  have h := congrArg (fun q : List Nat => q.getD 1 0) q23
  dsimp only at h
  rw [take_getD _ 2 1 (by decide)] at h
  simpa only [cc] using h

#print axioms caps_phase21_pair_profile
#print axioms caps_phase21_second_formula
#print axioms caps_phase23_second_formula
end W20ScalarT240.Terminal21PairFuture
