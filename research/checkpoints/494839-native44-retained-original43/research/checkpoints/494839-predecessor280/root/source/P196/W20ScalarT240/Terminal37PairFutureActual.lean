import P196.W20ScalarT240.Terminal37PairFutureAlgebra
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.ActualPrefixForward
import P196.W20ScalarT240.ColumnNormalization

namespace W20ScalarT240.Terminal37PairFuture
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
    headDigit (rows.getD (base+37) [])=12 ∧
    headDigit (rows.getD (base+38) [])=6 ∧
    headDigit (rows.getD (base+39) [])=10 ∧
    headDigit (rows.getD (base+40) [])=2 ∧
    headDigit (rows.getD (base+41) [])=2 := by
  have h37 := caps_head_bulk_except45 width rows hc (base+37)
    (phase_lt base hb 37 (by decide))
    (by rcases hb with rfl | rfl | rfl <;> decide)
  have h38 := caps_head_bulk_except45 width rows hc (base+38)
    (phase_lt base hb 38 (by decide))
    (by rcases hb with rfl | rfl | rfl <;> decide)
  have h39 := caps_head_bulk_except45 width rows hc (base+39)
    (phase_lt base hb 39 (by decide))
    (by rcases hb with rfl | rfl | rfl <;> decide)
  have h40 := caps_head_bulk_except45 width rows hc (base+40)
    (phase_lt base hb 40 (by decide))
    (by rcases hb with rfl | rfl | rfl <;> decide)
  have h41 := caps_head_bulk_except45 width rows hc (base+41)
    (phase_lt base hb 41 (by decide))
    (by rcases hb with rfl | rfl | rfl <;> decide)
  rcases hb with rfl | rfl | rfl <;> exact ⟨h37,h38,h39,h40,h41⟩

theorem caps_phase37_pair_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    ∃ a c : Fin 2,
      a.val=highCarryAt (rows.getD (base+37) []) (scalarCarry (base+37)) 2 ∧
      c.val=highCarryAt (rows.getD (base+39) []) (scalarCarry (base+39)) 2 ∧
      PairProfile ((rows.getD (base+37) []).getD 1 0) a.val c.val ∧
      (rows.getD (base+37) []).take 2=[12,11+4*a.val] ∧
      (rows.getD (base+38) []).take 2=[6,3+9*a.val] ∧
      (rows.getD (base+39) []).take 2=[10,9] ∧
      (rows.getD (base+40) []).take 2=[2,0] := by
  have hw : 2≤width := caps_width_two width rows hc
  have heads := actual_heads width rows hc base hb
  have ports := edge_ports width (base+37) _ _
    (actual_edge width rows hc (base+37) (phase_lt base hb 37 (by decide)))
  let v : Nat := (rows.getD (base+37) []).getD 1 0
  have q37 : (rows.getD (base+37) []).take 2=[12,v] := by
    have pair := take_two (rows.getD (base+37) []) (by rw [ports.1]; exact hw)
    simpa only [heads.1] using pair
  have vb : v≤18 := ports.2.2.1 v (List.mem_of_mem_take (by rw [q37]; simp))
  let V : Fin 19 := ⟨v,by omega⟩
  obtain ⟨a,aa,e37⟩ := caps_forward_prefix width rows hc base hb
    37 (by decide) 2 (by decide) hw 2 (by decide)
  have q38 : (rows.getD (base+38) []).take 2=row38 V a := by
    change (rows.getD (base+38) []).take 2=
      (step 37 ((rows.getD (base+37) []).take 2) a.val).take 2 at e37
    simpa only [q37,row38] using e37
  obtain ⟨b,ba,e38⟩ := caps_forward_prefix width rows hc base hb
    38 (by decide) 2 (by decide) hw 2 (by decide)
  have q39 : (rows.getD (base+39) []).take 2=row39 V a b := by
    change (rows.getD (base+39) []).take 2=
      (step 38 ((rows.getD (base+38) []).take 2) b.val).take 2 at e38
    simpa only [q38,row39] using e38
  obtain ⟨c,ca,e39⟩ := caps_forward_prefix width rows hc base hb
    39 (by decide) 2 (by decide) hw 2 (by decide)
  have q40 : (rows.getD (base+40) []).take 2=row40 V a b c := by
    change (rows.getD (base+40) []).take 2=
      (step 39 ((rows.getD (base+39) []).take 2) c.val).take 2 at e39
    simpa only [q39,row40] using e39
  obtain ⟨d,da,e40⟩ := caps_forward_prefix width rows hc base hb
    40 (by decide) 2 (by decide) hw 1 (by decide)
  have q41 : (rows.getD (base+41) []).take 1=row41 V a b c d := by
    change (rows.getD (base+41) []).take 1=
      (step 40 ((rows.getD (base+40) []).take 2) d.val).take 1 at e40
    simpa only [q40,row41] using e40
  have eh38 := congrArg headDigit q38
  have eh39 := congrArg headDigit q39
  have eh40 := congrArg headDigit q40
  have eh41 := congrArg headDigit q41
  rw [take_head _ 2 (by decide)] at eh38 eh39 eh40
  rw [take_head _ 1 (by decide)] at eh41
  have result := certificate V a b c d
    (eh38.symm.trans heads.2.1) (eh39.symm.trans heads.2.2.1)
    (eh40.symm.trans heads.2.2.2.1) (eh41.symm.trans heads.2.2.2.2)
  rcases result with ⟨profile,p38,p39,p40,_p41⟩
  have equation := pair_formula V.val a.val c.val profile
  exact ⟨a,c,aa,ca,profile,q37.trans (congrArg (fun x : Nat => [12,x]) equation.1),
    q38.trans p38,q39.trans p39,q40.trans p40⟩

theorem caps_phase37_second_cut_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (rows.getD (base+37) []).getD 1 0=
      11+4*highCarryAt (rows.getD (base+37) []) (scalarCarry (base+37)) 2 ∧
    highCarryAt (rows.getD (base+39) []) (scalarCarry (base+39)) 2=1 := by
  obtain ⟨a,c,aa,ca,p,_q37,_q38,_q39,_q40⟩ :=
    caps_phase37_pair_profile width rows hc base hb
  have equation := pair_formula _ a.val c.val p
  simpa only [aa,ca] using equation

theorem caps_phase39_40_fixed_pairs
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (rows.getD (base+39) []).take 2=[10,9] ∧
    (rows.getD (base+40) []).take 2=[2,0] := by
  obtain ⟨_a,_c,_aa,_ca,_p,_q37,_q38,q39,q40⟩ :=
    caps_phase37_pair_profile width rows hc base hb
  exact ⟨q39,q40⟩

#print axioms caps_phase37_pair_profile
#print axioms caps_phase37_second_cut_profile
#print axioms caps_phase39_40_fixed_pairs
end W20ScalarT240.Terminal37PairFuture
