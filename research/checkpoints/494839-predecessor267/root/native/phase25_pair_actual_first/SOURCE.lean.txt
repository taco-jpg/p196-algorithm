import P196.W20ScalarT240.Terminal25PairFutureAlgebra
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.ActualPrefixForward
import P196.W20ScalarT240.ColumnNormalization

namespace W20ScalarT240.Terminal25PairFuture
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
    headDigit (rows.getD (base+25) [])=8 ∧
    headDigit (rows.getD (base+26) [])=17 ∧
    headDigit (rows.getD (base+28) [])=9 ∧
    headDigit (rows.getD (base+29) [])=17 := by
  have h25 := caps_head_bulk_except45 width rows hc (base+25) (by omega)
    (by rcases hb with rfl | rfl | rfl <;> decide)
  have h26 := caps_head_bulk_except45 width rows hc (base+26) (by omega)
    (by rcases hb with rfl | rfl | rfl <;> decide)
  have h28 := caps_head_bulk_except45 width rows hc (base+28) (by omega)
    (by rcases hb with rfl | rfl | rfl <;> decide)
  have h29 := caps_head_bulk_except45 width rows hc (base+29) (by omega)
    (by rcases hb with rfl | rfl | rfl <;> decide)
  rcases hb with rfl | rfl | rfl <;> exact ⟨h25,h26,h28,h29⟩

theorem caps_phase25_pair_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    ∃ a : Fin 2,
      a.val=highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 2 ∧
      highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 2=0 ∧
      (rows.getD (base+25) []).take 2=[8,17-5*a.val] ∧
      (rows.getD (base+26) []).take 2=[17,14-9*a.val] ∧
      (rows.getD (base+27) []).take 2=[14,13] ∧
      (rows.getD (base+28) []).take 2=[9,7] := by
  have hw : 2≤width := caps_width_two width rows hc
  have heads := actual_heads width rows hc base hb
  have ports := edge_ports width (base+25) _ _
    (actual_edge width rows hc (base+25) (by omega))
  let v : Nat := (rows.getD (base+25) []).getD 1 0
  have q25 : (rows.getD (base+25) []).take 2=[8,v] := by
    have pair := take_two (rows.getD (base+25) []) (by rw [ports.1]; exact hw)
    simpa only [heads.1] using pair
  have vb : v≤18 := ports.2.2.1 v (List.mem_of_mem_take (by rw [q25]; simp))
  let V : Fin 19 := ⟨v,by omega⟩
  obtain ⟨a,aa,e25⟩ := caps_forward_prefix width rows hc base hb
    25 (by decide) 2 (by decide) hw 2 (by decide)
  have q26 : (rows.getD (base+26) []).take 2=row26 V a := by
    change (rows.getD (base+26) []).take 2=
      (step 25 ((rows.getD (base+25) []).take 2) a.val).take 2 at e25
    simpa only [q25,row26] using e25
  obtain ⟨b,ba,e26⟩ := caps_forward_prefix width rows hc base hb
    26 (by decide) 2 (by decide) hw 2 (by decide)
  have q27 : (rows.getD (base+27) []).take 2=row27 V a b := by
    change (rows.getD (base+27) []).take 2=
      (step 26 ((rows.getD (base+26) []).take 2) b.val).take 2 at e26
    simpa only [q26,row27] using e26
  obtain ⟨c,ca,e27⟩ := caps_forward_prefix width rows hc base hb
    27 (by decide) 2 (by decide) hw 2 (by decide)
  have q28 : (rows.getD (base+28) []).take 2=row28 V a b c := by
    change (rows.getD (base+28) []).take 2=
      (step 27 ((rows.getD (base+27) []).take 2) c.val).take 2 at e27
    simpa only [q27,row28] using e27
  obtain ⟨d,da,e28⟩ := caps_forward_prefix width rows hc base hb
    28 (by decide) 2 (by decide) hw 1 (by decide)
  have q29 : (rows.getD (base+29) []).take 1=row29 V a b c d := by
    change (rows.getD (base+29) []).take 1=
      (step 28 ((rows.getD (base+28) []).take 2) d.val).take 1 at e28
    simpa only [q28,row29] using e28
  have eh26 := congrArg headDigit q26
  have eh28 := congrArg headDigit q28
  have eh29 := congrArg headDigit q29
  rw [take_head _ 2 (by decide)] at eh26 eh28
  rw [take_head _ 1 (by decide)] at eh29
  have result := certificate V a b c d
    (eh26.symm.trans heads.2.1) (eh28.symm.trans heads.2.2.1)
    (eh29.symm.trans heads.2.2.2)
  rcases result with ⟨formula,c0,p26,p27,p28,_p29⟩
  change v=17-5*a.val at formula
  rw [formula] at q25
  exact ⟨a,aa,ca.symm.trans c0,q25,q26.trans p26,q27.trans p27,q28.trans p28⟩

theorem caps_phase25_pair_cover
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (rows.getD (base+25) []).take 2=[8,12] ∨
      (rows.getD (base+25) []).take 2=[8,17] := by
  obtain ⟨a,_ac,_c27,q25,_q26,_q27,_q28⟩ := caps_phase25_pair_profile width rows hc base hb
  have ha : a.val=0 ∨ a.val=1 := by omega
  rcases ha with ha | ha
  · exact Or.inr (by simpa only [ha] using q25)
  · exact Or.inl (by simpa only [ha] using q25)

theorem caps_phase27_cut_two_zero
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 2=0 := by
  obtain ⟨_a,_ac,c27,_q25,_q26,_q27,_q28⟩ := caps_phase25_pair_profile width rows hc base hb
  exact c27

#print axioms caps_phase25_pair_profile
#print axioms caps_phase25_pair_cover
#print axioms caps_phase27_cut_two_zero
end W20ScalarT240.Terminal25PairFuture
