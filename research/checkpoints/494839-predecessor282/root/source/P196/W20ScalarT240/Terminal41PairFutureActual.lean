import P196.W20ScalarT240.Terminal41PairFutureAlgebra
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.ActualPrefixForward
import P196.W20ScalarT240.ShiftedColumnTrap

namespace W20ScalarT240.Terminal41PairFuture
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤45) : base+t<240 := by omega

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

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

private theorem actual_heads
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    headDigit (rows.getD (base+41) [])=2 ∧
    headDigit (rows.getD (base+42) [])=4 ∧
    headDigit (rows.getD (base+43) [])=11 ∧
    headDigit (rows.getD (base+44) [])=3 ∧
    headDigit (rows.getD (base+45) [])∈[4,9] := by
  have h41 := caps_head_bulk_except45 width rows hc (base+41)
    (phase_lt base 41 hb (by decide)) (by rcases hb with rfl | rfl | rfl <;> decide)
  have h42 := caps_head_bulk_except45 width rows hc (base+42)
    (phase_lt base 42 hb (by decide)) (by rcases hb with rfl | rfl | rfl <;> decide)
  have h43 := caps_head_bulk_except45 width rows hc (base+43)
    (phase_lt base 43 hb (by decide)) (by rcases hb with rfl | rfl | rfl <;> decide)
  have h44 := caps_head_bulk_except45 width rows hc (base+44)
    (phase_lt base 44 hb (by decide)) (by rcases hb with rfl | rfl | rfl <;> decide)
  have h45 := caps_head_domain width rows hc (base+45) (phase_lt base 45 hb (by decide))
  rcases hb with rfl | rfl | rfl <;> exact ⟨h41,h42,h43,h44,h45⟩

private theorem shifted_phases (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (base+42)-1=base+41 ∧ (base+41+1)%240=base+42 ∧
    (base+42+1)%240=base+43 ∧ base+41<240 ∧ base+42<240 ∧
    clock ((base+42)-1)=0 ∧ advance ((base+42)-1)≠1 ∧
    clock (base+42)=1 ∧ advance (base+42)≠1 := by
  rcases hb with rfl | rfl | rfl <;> decide

private theorem low_exit_zero (l : Nat) (hl : l≤1) : (norm [4,9] l).2=0 := by
  have cases : l=0 ∨ l=1 := by omega
  rcases cases with rfl | rfl <;> rfl

theorem caps_phase42_four_nine_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (q42 : (rows.getD (base+42) []).take 2=[4,9])
    (cut42 : highCarryAt (rows.getD (base+42) []) (scalarCarry (base+42)) 2=1)
    (cut43 : highCarryAt (rows.getD (base+43) []) (scalarCarry (base+43)) 2=1) : False := by
  have hw := caps_width_two width rows hc
  obtain ⟨prev,next41,next42,lt41,lt42,clockA,advanceA,clockB,advanceB⟩ :=
    shifted_phases base hb
  have edgeA0 := actual_edge width rows hc (base+41) lt41
  have edgeA : edgeB width ((base+42)-1) (rows.getD (base+41) [])
      (rows.getD (base+42) [])=true := by simpa only [prev,next41] using edgeA0
  have edgeB0 := actual_edge width rows hc (base+42) lt42
  have edgeB' : edgeB width (base+42) (rows.getD (base+42) [])
      (rows.getD (base+43) [])=true := by simpa only [next42] using edgeB0
  have lo : lowCarryAt (rows.getD (base+42) [])
      (leftLow (base+42) (cut (base+42))) 2=0 := by
    change (norm ((rows.getD (base+42) []).take 2)
      (leftLow (base+42) (cut (base+42)))).2=0
    rw [q42]
    exact low_exit_zero _ (leftLow_le_one _ _)
  have ports := edge_ports width (base+42) _ _ edgeB'
  have value42 : (rows.getD (base+42) []).getD 1 0=9 :=
    take_value _ _ 2 1 (by decide) q42
  have prevB : highDigitAt (rows.getD (base+42) []) (scalarCarry (base+42)) 1=0 := by
    rw [highDigitAt_eq _ _ 1 (by rw [ports.1]; exact Nat.lt_of_lt_of_le (by decide) hw)]
    change ((rows.getD (base+42) []).getD 1 0+
      highCarryAt (rows.getD (base+42) []) (scalarCarry (base+42)) 2)%10=0
    rw [value42,cut42]
  have nextCut : highCarryAt (rows.getD (base+43) [])
      (scalarCarry ((base+42+1)%240)) 2=1 := by simpa only [next42] using cut43
  exact ShiftedColumnTrap.shifted_no_trap width (base+42)
    (rows.getD (base+41) []) (rows.getD (base+42) []) (rows.getD (base+43) [])
    edgeA edgeB' clockA advanceA clockB advanceB 2 (by decide) hw lo cut42 nextCut prevB

structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (v : Fin 19) (a b c d : Fin 2) : Prop where
  vval : v.val=(rows.getD (base+41) []).getD 1 0
  acut : a.val=highCarryAt (rows.getD (base+41) []) (scalarCarry (base+41)) 2
  bcut : b.val=highCarryAt (rows.getD (base+42) []) (scalarCarry (base+42)) 2
  ccut : c.val=highCarryAt (rows.getD (base+43) []) (scalarCarry (base+43)) 2
  dcut : d.val=highCarryAt (rows.getD (base+44) []) (scalarCarry (base+44)) 2
  q41 : (rows.getD (base+41) []).take 2=[2,v.val]
  q42 : (rows.getD (base+42) []).take 2=row42 v a
  q43 : (rows.getD (base+43) []).take 2=row43 v a b
  q44 : (rows.getD (base+44) []).take 2=row44 v a b c
  q45 : (rows.getD (base+45) []).take 1=row45 v a b c d
  reduced : RegularProfile v.val a.val c.val
    ((rows.getD (base+42) []).take 2) ((rows.getD (base+43) []).take 2)
    ((rows.getD (base+44) []).take 2) ((rows.getD (base+45) []).take 1)

theorem caps_phase41_pair_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    ∃ v : Fin 19, ∃ a b c d : Fin 2, ActualProfile rows base v a b c d := by
  have hw := caps_width_two width rows hc
  have heads := actual_heads width rows hc base hb
  have ports := edge_ports width (base+41) _ _
    (actual_edge width rows hc (base+41) (phase_lt base 41 hb (by decide)))
  let v := (rows.getD (base+41) []).getD 1 0
  have q41raw : (rows.getD (base+41) []).take 2=[2,v] := by
    have pair := take_two (rows.getD (base+41) []) (by rw [ports.1]; exact hw)
    simpa only [heads.1] using pair
  have vb : v≤18 := ports.2.2.1 v (List.mem_of_mem_take (by rw [q41raw]; simp))
  let V : Fin 19 := ⟨v,Nat.lt_succ_of_le vb⟩
  have q41 : (rows.getD (base+41) []).take 2=[2,V.val] := q41raw
  obtain ⟨a,araw,e41⟩ := caps_forward_prefix width rows hc base hb
    41 (by decide) 2 (by decide) hw 2 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+41) []) (scalarCarry (base+41)) 2 := araw
  have q42 : (rows.getD (base+42) []).take 2=row42 V a := by
    change (rows.getD (base+42) []).take 2=
      (step 41 ((rows.getD (base+41) []).take 2) a.val).take 2 at e41
    rw [q41] at e41
    exact e41
  obtain ⟨b,braw,e42⟩ := caps_forward_prefix width rows hc base hb
    42 (by decide) 2 (by decide) hw 2 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+42) []) (scalarCarry (base+42)) 2 := braw
  have q43 : (rows.getD (base+43) []).take 2=row43 V a b := by
    change (rows.getD (base+43) []).take 2=
      (step 42 ((rows.getD (base+42) []).take 2) b.val).take 2 at e42
    rw [q42] at e42
    exact e42
  obtain ⟨c,craw,e43⟩ := caps_forward_prefix width rows hc base hb
    43 (by decide) 2 (by decide) hw 2 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+43) []) (scalarCarry (base+43)) 2 := craw
  have q44 : (rows.getD (base+44) []).take 2=row44 V a b c := by
    change (rows.getD (base+44) []).take 2=
      (step 43 ((rows.getD (base+43) []).take 2) c.val).take 2 at e43
    rw [q43] at e43
    exact e43
  obtain ⟨d,draw,e44⟩ := caps_forward_prefix width rows hc base hb
    44 (by decide) 2 (by decide) hw 1 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+44) []) (scalarCarry (base+44)) 2 := draw
  have q45 : (rows.getD (base+45) []).take 1=row45 V a b c d := by
    change (rows.getD (base+45) []).take 1=
      (step 44 ((rows.getD (base+44) []).take 2) d.val).take 1 at e44
    rw [q44] at e44
    exact e44
  have eh42 := congrArg headDigit q42
  have eh43 := congrArg headDigit q43
  have eh44 := congrArg headDigit q44
  have eh45 := congrArg headDigit q45
  rw [take_head _ 2 (by decide)] at eh42 eh43 eh44
  rw [take_head _ 1 (by decide)] at eh45
  have lastHead : headDigit (row45 V a b c d)∈[4,9] := by
    rw [←eh45]
    exact heads.2.2.2.2
  have checked := certificate V a b c d (eh42.symm.trans heads.2.1)
    (eh43.symm.trans heads.2.2.1) (eh44.symm.trans heads.2.2.2.1) lastHead
  have raw : Profile V.val a.val b.val c.val
      ((rows.getD (base+42) []).take 2) ((rows.getD (base+43) []).take 2)
      ((rows.getD (base+44) []).take 2) ((rows.getD (base+45) []).take 1) := by
    rw [q42,q43,q44,q45]
    exact checked
  have reduced : RegularProfile V.val a.val c.val
      ((rows.getD (base+42) []).take 2) ((rows.getD (base+43) []).take 2)
      ((rows.getD (base+44) []).take 2) ((rows.getD (base+45) []).take 1) := by
    rcases raw with regular | bad
    · exact regular
    · exact False.elim (caps_phase42_four_nine_excluded width rows hc base hb
        bad.2.2.2.2.1 (bcut.symm.trans bad.2.2.1) (ccut.symm.trans bad.2.2.2.1))
  exact ⟨V,a,b,c,d,{
    vval := rfl, acut := acut, bcut := bcut, ccut := ccut, dcut := dcut,
    q41 := q41, q42 := q42, q43 := q43, q44 := q44, q45 := q45, reduced := reduced }⟩

theorem caps_phase41_second_formula
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (rows.getD (base+41) []).getD 1 0=
      3+4*highCarryAt (rows.getD (base+41) []) (scalarCarry (base+41)) 2+
        highCarryAt (rows.getD (base+43) []) (scalarCarry (base+43)) 2 := by
  obtain ⟨v,a,b,c,d,p⟩ := caps_phase41_pair_profile width rows hc base hb
  have formula := regular_formula v.val a.val c.val _ _ _ _ p.reduced
  simpa only [p.vval,p.acut,p.ccut] using formula

#print axioms caps_phase42_four_nine_excluded
#print axioms caps_phase41_pair_profile
#print axioms caps_phase41_second_formula
end W20ScalarT240.Terminal41PairFuture
