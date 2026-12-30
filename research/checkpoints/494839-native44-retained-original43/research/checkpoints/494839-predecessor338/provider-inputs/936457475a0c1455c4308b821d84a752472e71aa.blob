import P196.W20ScalarT240.Terminal33PairFutureAlgebra
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.ActualPrefixForward
import P196.W20ScalarT240.ColumnNormalization

namespace W20ScalarT240.Terminal33PairFuture
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private theorem phase_lt (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (t : Nat) (ht : t<80) : base+t<240 := by
  rcases hb with rfl | rfl | rfl <;> omega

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
    headDigit (rows.getD (base+33) [])=10 ∧
    headDigit (rows.getD (base+34) [])=1 ∧
    headDigit (rows.getD (base+36) [])=13 ∧
    headDigit (rows.getD (base+37) [])=12 := by
  have h33 := caps_head_bulk_except45 width rows hc (base+33)
    (phase_lt base hb 33 (by decide))
    (by rcases hb with rfl | rfl | rfl <;> decide)
  have h34 := caps_head_bulk_except45 width rows hc (base+34)
    (phase_lt base hb 34 (by decide))
    (by rcases hb with rfl | rfl | rfl <;> decide)
  have h36 := caps_head_bulk_except45 width rows hc (base+36)
    (phase_lt base hb 36 (by decide))
    (by rcases hb with rfl | rfl | rfl <;> decide)
  have h37 := caps_head_bulk_except45 width rows hc (base+37)
    (phase_lt base hb 37 (by decide))
    (by rcases hb with rfl | rfl | rfl <;> decide)
  rcases hb with rfl | rfl | rfl <;> exact ⟨h33,h34,h36,h37⟩

theorem caps_phase33_pair_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    ∃ a c : Fin 2,
      a.val=highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 2 ∧
      c.val=highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 2 ∧
      PairProfile ((rows.getD (base+33) []).getD 1 0) a.val c.val ∧
      (rows.getD (base+33) []).take 2=[10,1+4*a.val+2*c.val] ∧
      (rows.getD (base+34) []).take 2=[1,3+9*a.val+4*c.val] ∧
      (rows.getD (base+35) []).take 2=[6,4+4*c.val] ∧
      (rows.getD (base+36) []).take 2=[13,8+9*c.val] := by
  have hw : 2≤width := caps_width_two width rows hc
  have heads := actual_heads width rows hc base hb
  have ports := edge_ports width (base+33) _ _
    (actual_edge width rows hc (base+33) (phase_lt base hb 33 (by decide)))
  let v : Nat := (rows.getD (base+33) []).getD 1 0
  have q33 : (rows.getD (base+33) []).take 2=[10,v] := by
    have pair := take_two (rows.getD (base+33) []) (by rw [ports.1]; exact hw)
    simpa only [heads.1] using pair
  have vb : v≤18 := ports.2.2.1 v (List.mem_of_mem_take (by rw [q33]; simp))
  let V : Fin 19 := ⟨v,by omega⟩
  obtain ⟨a,aa,e33⟩ := caps_forward_prefix width rows hc base hb
    33 (by decide) 2 (by decide) hw 2 (by decide)
  have q34 : (rows.getD (base+34) []).take 2=row34 V a := by
    change (rows.getD (base+34) []).take 2=
      (step 33 ((rows.getD (base+33) []).take 2) a.val).take 2 at e33
    simpa only [q33,row34] using e33
  obtain ⟨b,ba,e34⟩ := caps_forward_prefix width rows hc base hb
    34 (by decide) 2 (by decide) hw 2 (by decide)
  have q35 : (rows.getD (base+35) []).take 2=row35 V a b := by
    change (rows.getD (base+35) []).take 2=
      (step 34 ((rows.getD (base+34) []).take 2) b.val).take 2 at e34
    simpa only [q34,row35] using e34
  obtain ⟨c,ca,e35⟩ := caps_forward_prefix width rows hc base hb
    35 (by decide) 2 (by decide) hw 2 (by decide)
  have q36 : (rows.getD (base+36) []).take 2=row36 V a b c := by
    change (rows.getD (base+36) []).take 2=
      (step 35 ((rows.getD (base+35) []).take 2) c.val).take 2 at e35
    simpa only [q35,row36] using e35
  obtain ⟨d,da,e36⟩ := caps_forward_prefix width rows hc base hb
    36 (by decide) 2 (by decide) hw 1 (by decide)
  have q37 : (rows.getD (base+37) []).take 1=row37 V a b c d := by
    change (rows.getD (base+37) []).take 1=
      (step 36 ((rows.getD (base+36) []).take 2) d.val).take 1 at e36
    simpa only [q36,row37] using e36
  have eh34 := congrArg headDigit q34
  have eh36 := congrArg headDigit q36
  have eh37 := congrArg headDigit q37
  rw [take_head _ 2 (by decide)] at eh34 eh36
  rw [take_head _ 1 (by decide)] at eh37
  have result := certificate V a b c d
    (eh34.symm.trans heads.2.1) (eh36.symm.trans heads.2.2.1)
    (eh37.symm.trans heads.2.2.2)
  rcases result with ⟨profile,p34,p35,p36,_p37⟩
  have equation := pair_formula V.val a.val c.val profile
  exact ⟨a,c,aa,ca,profile,q33.trans (congrArg (fun x : Nat => [10,x]) equation),
    q34.trans p34,q35.trans p35,q36.trans p36⟩

theorem caps_phase33_second_formula
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (rows.getD (base+33) []).getD 1 0=
      1+4*highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 2+
        2*highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 2 := by
  obtain ⟨a,c,aa,ca,profile,_q33,_q34,_q35,_q36⟩ :=
    caps_phase33_pair_profile width rows hc base hb
  have equation := pair_formula ((rows.getD (base+33) []).getD 1 0) a.val c.val profile
  simpa only [aa,ca] using equation

theorem caps_phase35_second_formula
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (rows.getD (base+35) []).getD 1 0=
      4+4*highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 2 := by
  obtain ⟨_a,c,_aa,ca,_profile,_q33,_q34,q35,_q36⟩ :=
    caps_phase33_pair_profile width rows hc base hb
  have value : ((rows.getD (base+35) []).take 2).getD 1 0=4+4*c.val :=
    congrArg (fun q : List Nat => q.getD 1 0) q35
  rw [take_getD _ 2 1 (by decide)] at value
  simpa only [ca] using value

theorem caps_phase33_second_cover
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (rows.getD (base+33) []).getD 1 0=1 ∨
    (rows.getD (base+33) []).getD 1 0=3 ∨
    (rows.getD (base+33) []).getD 1 0=5 ∨
    (rows.getD (base+33) []).getD 1 0=7 := by
  obtain ⟨_a,_c,_aa,_ca,profile,_q33,_q34,_q35,_q36⟩ :=
    caps_phase33_pair_profile width rows hc base hb
  rcases profile with h | h | h | h <;> omega

#print axioms caps_phase33_pair_profile
#print axioms caps_phase33_second_formula
#print axioms caps_phase35_second_formula
#print axioms caps_phase33_second_cover
end W20ScalarT240.Terminal33PairFuture
