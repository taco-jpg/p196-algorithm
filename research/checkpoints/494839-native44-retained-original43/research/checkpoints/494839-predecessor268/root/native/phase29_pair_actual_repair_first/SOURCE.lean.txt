import P196.W20ScalarT240.Terminal29PairFutureAlgebra
import P196.W20ScalarT240.Terminal21RigidFutureActual
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.ActualPrefixForward
import P196.W20ScalarT240.ColumnNormalization

namespace W20ScalarT240.Terminal29PairFuture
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
    headDigit (rows.getD (base+29) [])=17 ∧
    headDigit (rows.getD (base+30) [])=15 ∧
    headDigit (rows.getD (base+32) [])=18 ∧
    headDigit (rows.getD (base+33) [])=10 := by
  have h29 := caps_head_bulk_except45 width rows hc (base+29) (by omega)
    (by rcases hb with rfl | rfl | rfl <;> decide)
  have h30 := caps_head_bulk_except45 width rows hc (base+30) (by omega)
    (by rcases hb with rfl | rfl | rfl <;> decide)
  have h32 := caps_head_bulk_except45 width rows hc (base+32) (by omega)
    (by rcases hb with rfl | rfl | rfl <;> decide)
  have h33 := caps_head_bulk_except45 width rows hc (base+33) (by omega)
    (by rcases hb with rfl | rfl | rfl <;> decide)
  rcases hb with rfl | rfl | rfl <;> exact ⟨h29,h30,h32,h33⟩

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

theorem caps_phase29_pair_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    ∃ a c : Fin 2,
      a.val=highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 2 ∧
      c.val=highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 2 ∧
      PairProfile ((rows.getD (base+29) []).getD 1 0) a.val c.val ∧
      (rows.getD (base+29) []).take 2=[17,(rows.getD (base+29) []).getD 1 0] ∧
      (rows.getD (base+30) []).take 2=
        [15,if (rows.getD (base+29) []).getD 1 0=11 then 4
          else if (rows.getD (base+29) []).getD 1 0=16 then 13 else 18] ∧
      (rows.getD (base+31) []).take 2=
        [8,if (rows.getD (base+29) []).getD 1 0=18 then 15 else 10] ∧
      (rows.getD (base+32) []).take 2=
        [18,if (rows.getD (base+29) []).getD 1 0=18 then 10 else 1] := by
  have hw : 2≤width := caps_width_two width rows hc
  have heads := actual_heads width rows hc base hb
  have ports := edge_ports width (base+29) _ _
    (actual_edge width rows hc (base+29) (by omega))
  let v : Nat := (rows.getD (base+29) []).getD 1 0
  have q29 : (rows.getD (base+29) []).take 2=[17,v] := by
    have pair := take_two (rows.getD (base+29) []) (by rw [ports.1]; exact hw)
    simpa only [heads.1] using pair
  have vb : v≤18 := ports.2.2.1 v (List.mem_of_mem_take (by rw [q29]; simp))
  let V : Fin 19 := ⟨v,by omega⟩
  obtain ⟨a,aa,e29⟩ := caps_forward_prefix width rows hc base hb
    29 (by decide) 2 (by decide) hw 2 (by decide)
  have q30 : (rows.getD (base+30) []).take 2=row30 V a := by
    change (rows.getD (base+30) []).take 2=
      (step 29 ((rows.getD (base+29) []).take 2) a.val).take 2 at e29
    simpa only [q29,row30] using e29
  obtain ⟨b,ba,e30⟩ := caps_forward_prefix width rows hc base hb
    30 (by decide) 2 (by decide) hw 2 (by decide)
  have q31 : (rows.getD (base+31) []).take 2=row31 V a b := by
    change (rows.getD (base+31) []).take 2=
      (step 30 ((rows.getD (base+30) []).take 2) b.val).take 2 at e30
    simpa only [q30,row31] using e30
  obtain ⟨c,ca,e31⟩ := caps_forward_prefix width rows hc base hb
    31 (by decide) 2 (by decide) hw 2 (by decide)
  have q32 : (rows.getD (base+32) []).take 2=row32 V a b c := by
    change (rows.getD (base+32) []).take 2=
      (step 31 ((rows.getD (base+31) []).take 2) c.val).take 2 at e31
    simpa only [q31,row32] using e31
  obtain ⟨d,da,e32⟩ := caps_forward_prefix width rows hc base hb
    32 (by decide) 2 (by decide) hw 1 (by decide)
  have q33 : (rows.getD (base+33) []).take 1=row33 V a b c d := by
    change (rows.getD (base+33) []).take 1=
      (step 32 ((rows.getD (base+32) []).take 2) d.val).take 1 at e32
    simpa only [q32,row33] using e32
  have eh30 := congrArg headDigit q30
  have eh32 := congrArg headDigit q32
  have eh33 := congrArg headDigit q33
  rw [take_head _ 2 (by decide)] at eh30 eh32
  rw [take_head _ 1 (by decide)] at eh33
  have result := certificate V a b c d
    (eh30.symm.trans heads.2.1) (eh32.symm.trans heads.2.2.1)
    (eh33.symm.trans heads.2.2.2)
  rcases result with ⟨profile,p30,p31,p32,_p33⟩
  exact ⟨a,c,aa,ca,profile,q29,q30.trans p30,q31.trans p31,q32.trans p32⟩

theorem caps_phase29_pair_entry
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    ∃ a : Fin 2,
      a.val=highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 2 ∧
      PairEntry ((rows.getD (base+29) []).take 2) a.val := by
  obtain ⟨a,c,aa,_ca,profile,q29,_q30,_q31,_q32⟩ :=
    caps_phase29_pair_profile width rows hc base hb
  refine ⟨a,aa,?_⟩
  rcases profile with ⟨v11,a1,_c1⟩ | ⟨v16,a0,_c1⟩ | ⟨v18,a1,_c0⟩
  · exact Or.inl ⟨by simpa only [v11] using q29,a1⟩
  · exact Or.inr (Or.inl ⟨by simpa only [v16] using q29,a0⟩)
  · exact Or.inr (Or.inr ⟨by simpa only [v18] using q29,a1⟩)

theorem caps_phase29_selected_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hpair : (rows.getD (base+29) []).take 2=[17,11] ∨
      (rows.getD (base+29) []).take 2=[17,16]) :
    ∃ a : Fin 2,
      a.val=highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 2 ∧
      highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 2=1 ∧
      (rows.getD (base+29) []).take 2=[17,16-5*a.val] ∧
      (rows.getD (base+30) []).take 2=[15,13-9*a.val] ∧
      (rows.getD (base+31) []).take 2=[8,10] ∧
      (rows.getD (base+32) []).take 2=[18,1] := by
  obtain ⟨a,c,aa,ca,profile,q29,q30,q31,q32⟩ :=
    caps_phase29_pair_profile width rows hc base hb
  have vgood : (rows.getD (base+29) []).getD 1 0=11 ∨
      (rows.getD (base+29) []).getD 1 0=16 := by
    rcases hpair with h | h
    · have value := congrArg (fun q : List Nat => q.getD 1 0) h
      dsimp only at value
      rw [take_getD _ 2 1 (by decide)] at value
      exact Or.inl value
    · have value := congrArg (fun q : List Nat => q.getD 1 0) h
      dsimp only at value
      rw [take_getD _ 2 1 (by decide)] at value
      exact Or.inr value
  rcases profile with ⟨v11,a1,c1⟩ | ⟨v16,a0,c1⟩ | ⟨v18,_a1,_c0⟩
  · rw [v11] at q30 q31 q32
    refine ⟨a,aa,ca.symm.trans c1,?_,?_,?_,?_⟩
    · simpa only [v11,a1] using q29
    · simpa [v11,a1] using q30
    · simpa [v11] using q31
    · simpa [v11] using q32
  · rw [v16] at q30 q31 q32
    refine ⟨a,aa,ca.symm.trans c1,?_,?_,?_,?_⟩
    · simpa only [v16,a0] using q29
    · simpa [v16,a0] using q30
    · simpa [v16] using q31
    · simpa [v16] using q32
  · rcases vgood with vgood | vgood <;> omega

theorem caps_phase29_second_le_seventeen
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (rows.getD (base+29) []).getD 1 0≤17 := by
  have hw := caps_width_three width rows hc
  have rigid := Terminal21RigidFuture.caps_phase25_forward_rigid width rows hc base hb
  have pair28 : (rows.getD (base+28) []).take 2=[9,7] := rigid.2.2.2.2.2
  have ports := edge_ports width (base+28) _ _
    (actual_edge width rows hc (base+28) (by omega))
  let x : Nat := (rows.getD (base+28) []).getD 2 0
  have q28 : (rows.getD (base+28) []).take 3=[9,7,x] := by
    rw [take_three_from_pair _ (by rw [ports.1]; exact hw),pair28]
    rfl
  have xb : x≤18 := ports.2.2.1 x (List.mem_of_mem_take (by rw [q28]; simp))
  obtain ⟨d,_da,e28⟩ := caps_forward_prefix width rows hc base hb
    28 (by decide) 3 (by decide) hw 2 (by decide)
  have q29 : (rows.getD (base+29) []).take 2=[17,x%10+7+(x+d.val)/10] := by
    change (rows.getD (base+29) []).take 2=
      (step 28 ((rows.getD (base+28) []).take 3) d.val).take 2 at e28
    simpa only [q28,step28_prefix x d.val xb (Nat.le_of_lt_succ d.isLt)] using e28
  have value := congrArg (fun q : List Nat => q.getD 1 0) q29
  dsimp only at value
  rw [take_getD _ 2 1 (by decide)] at value
  rw [value]
  exact step28_second_bound x d.val xb (Nat.le_of_lt_succ d.isLt)

theorem caps_phase29_two_pair_cover
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (rows.getD (base+29) []).take 2=[17,11] ∨
      (rows.getD (base+29) []).take 2=[17,16] := by
  obtain ⟨_a,_c,_aa,_ca,profile,q29,_q30,_q31,_q32⟩ :=
    caps_phase29_pair_profile width rows hc base hb
  have bound := caps_phase29_second_le_seventeen width rows hc base hb
  rcases profile with ⟨v11,_,_⟩ | ⟨v16,_,_⟩ | ⟨v18,_,_⟩
  · exact Or.inl (by simpa only [v11] using q29)
  · exact Or.inr (by simpa only [v16] using q29)
  · omega

theorem caps_phase29_forward_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    ∃ a : Fin 2,
      a.val=highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 2 ∧
      highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 2=1 ∧
      (rows.getD (base+29) []).take 2=[17,16-5*a.val] ∧
      (rows.getD (base+30) []).take 2=[15,13-9*a.val] ∧
      (rows.getD (base+31) []).take 2=[8,10] ∧
      (rows.getD (base+32) []).take 2=[18,1] := by
  exact caps_phase29_selected_profile width rows hc base hb
    (caps_phase29_two_pair_cover width rows hc base hb)

#print axioms caps_phase29_second_le_seventeen
#print axioms caps_phase29_two_pair_cover
#print axioms caps_phase29_forward_profile
#print axioms caps_phase29_pair_profile
#print axioms caps_phase29_pair_entry
#print axioms caps_phase29_selected_profile
end W20ScalarT240.Terminal29PairFuture
