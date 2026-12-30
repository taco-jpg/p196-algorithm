import P196.W20ScalarT240.Terminal45PairFutureAlgebra
import P196.W20ScalarT240.Terminal41PairFutureActual

namespace W20ScalarT240.Terminal45PairFuture
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤49) : base+t<240 := by omega

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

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

private theorem head_index (h : Nat) (hh : h∈[4,9]) : ∃ j : Fin 2, h=4+5*j.val := by
  have choices : h=4 ∨ h=9 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using hh
  rcases choices with h4 | h9
  · exact ⟨0,h4⟩
  · exact ⟨1,h9⟩

private theorem actual_heads
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    headDigit (rows.getD (base+45) [])∈[4,9] ∧
    headDigit (rows.getD (base+46) [])=9 ∧
    headDigit (rows.getD (base+47) [])=13 ∧
    headDigit (rows.getD (base+48) [])=7 ∧
    headDigit (rows.getD (base+49) [])=10 := by
  have h45 := caps_head_domain width rows hc (base+45) (phase_lt base 45 hb (by decide))
  have h46 := caps_head_bulk_except45 width rows hc (base+46)
    (phase_lt base 46 hb (by decide)) (by rcases hb with rfl | rfl | rfl <;> decide)
  have h47 := caps_head_bulk_except45 width rows hc (base+47)
    (phase_lt base 47 hb (by decide)) (by rcases hb with rfl | rfl | rfl <;> decide)
  have h48 := caps_head_bulk_except45 width rows hc (base+48)
    (phase_lt base 48 hb (by decide)) (by rcases hb with rfl | rfl | rfl <;> decide)
  have h49 := caps_head_bulk_except45 width rows hc (base+49)
    (phase_lt base 49 hb (by decide)) (by rcases hb with rfl | rfl | rfl <;> decide)
  rcases hb with rfl | rfl | rfl <;> exact ⟨h45,h46,h47,h48,h49⟩

structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (j : Fin 2) (v : Fin 19) (a b c d : Fin 2) : Prop where
  hval : headDigit (rows.getD (base+45) [])=4+5*j.val
  vval : v.val=(rows.getD (base+45) []).getD 1 0
  acut : a.val=highCarryAt (rows.getD (base+45) []) (scalarCarry (base+45)) 2
  bcut : b.val=highCarryAt (rows.getD (base+46) []) (scalarCarry (base+46)) 2
  ccut : c.val=highCarryAt (rows.getD (base+47) []) (scalarCarry (base+47)) 2
  dcut : d.val=highCarryAt (rows.getD (base+48) []) (scalarCarry (base+48)) 2
  q45 : (rows.getD (base+45) []).take 2=[4+5*j.val,v.val]
  q46 : (rows.getD (base+46) []).take 2=row46 j v a
  q47 : (rows.getD (base+47) []).take 2=row47 j v a b
  q48 : (rows.getD (base+48) []).take 2=row48 j v a b c
  q49 : (rows.getD (base+49) []).take 1=row49 j v a b c d
  reduced : Profile j.val v.val a.val c.val
    ((rows.getD (base+46) []).take 2) ((rows.getD (base+47) []).take 2)
    ((rows.getD (base+48) []).take 2) ((rows.getD (base+49) []).take 1)

theorem caps_phase45_pair_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    ∃ j : Fin 2, ∃ v : Fin 19, ∃ a b c d : Fin 2, ActualProfile rows base j v a b c d := by
  have hw := caps_width_two width rows hc
  have heads := actual_heads width rows hc base hb
  obtain ⟨j,hval⟩ := head_index _ heads.1
  have ports := edge_ports width (base+45) _ _
    (actual_edge width rows hc (base+45) (phase_lt base 45 hb (by decide)))
  let v := (rows.getD (base+45) []).getD 1 0
  have q45raw : (rows.getD (base+45) []).take 2=[4+5*j.val,v] := by
    have pair := take_two (rows.getD (base+45) []) (by rw [ports.1]; exact hw)
    simpa only [hval] using pair
  have vb : v≤18 := ports.2.2.1 v (List.mem_of_mem_take (by rw [q45raw]; simp))
  let V : Fin 19 := ⟨v,Nat.lt_succ_of_le vb⟩
  have q45 : (rows.getD (base+45) []).take 2=[4+5*j.val,V.val] := q45raw
  obtain ⟨a,araw,e45⟩ := caps_forward_prefix width rows hc base hb
    45 (by decide) 2 (by decide) hw 2 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+45) []) (scalarCarry (base+45)) 2 := araw
  have q46 : (rows.getD (base+46) []).take 2=row46 j V a := by
    change (rows.getD (base+46) []).take 2=
      (step 45 ((rows.getD (base+45) []).take 2) a.val).take 2 at e45
    rw [q45] at e45
    exact e45
  obtain ⟨b,braw,e46⟩ := caps_forward_prefix width rows hc base hb
    46 (by decide) 2 (by decide) hw 2 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+46) []) (scalarCarry (base+46)) 2 := braw
  have q47 : (rows.getD (base+47) []).take 2=row47 j V a b := by
    change (rows.getD (base+47) []).take 2=
      (step 46 ((rows.getD (base+46) []).take 2) b.val).take 2 at e46
    rw [q46] at e46
    exact e46
  obtain ⟨c,craw,e47⟩ := caps_forward_prefix width rows hc base hb
    47 (by decide) 2 (by decide) hw 2 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+47) []) (scalarCarry (base+47)) 2 := craw
  have q48 : (rows.getD (base+48) []).take 2=row48 j V a b c := by
    change (rows.getD (base+48) []).take 2=
      (step 47 ((rows.getD (base+47) []).take 2) c.val).take 2 at e47
    rw [q47] at e47
    exact e47
  obtain ⟨d,draw,e48⟩ := caps_forward_prefix width rows hc base hb
    48 (by decide) 2 (by decide) hw 1 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+48) []) (scalarCarry (base+48)) 2 := draw
  have q49 : (rows.getD (base+49) []).take 1=row49 j V a b c d := by
    change (rows.getD (base+49) []).take 1=
      (step 48 ((rows.getD (base+48) []).take 2) d.val).take 1 at e48
    rw [q48] at e48
    exact e48
  have eh46 := congrArg headDigit q46
  have eh47 := congrArg headDigit q47
  have eh48 := congrArg headDigit q48
  have eh49 := congrArg headDigit q49
  rw [take_head _ 2 (by decide)] at eh46 eh47 eh48
  rw [take_head _ 1 (by decide)] at eh49
  have checked := certificate j V a b c d (eh46.symm.trans heads.2.1)
    (eh47.symm.trans heads.2.2.1) (eh48.symm.trans heads.2.2.2.1)
    (eh49.symm.trans heads.2.2.2.2)
  have reduced : Profile j.val V.val a.val c.val
      ((rows.getD (base+46) []).take 2) ((rows.getD (base+47) []).take 2)
      ((rows.getD (base+48) []).take 2) ((rows.getD (base+49) []).take 1) := by
    rw [q46,q47,q48,q49]
    exact checked
  exact ⟨j,V,a,b,c,d,{
    hval := hval, vval := rfl, acut := acut, bcut := bcut, ccut := ccut, dcut := dcut,
    q45 := q45, q46 := q46, q47 := q47, q48 := q48, q49 := q49, reduced := reduced }⟩

theorem caps_phase45_second_formula
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (rows.getD (base+45) []).getD 1 0=
      5+2*highCarryAt (rows.getD (base+47) []) (scalarCarry (base+47)) 2 := by
  obtain ⟨j,v,a,b,c,d,p⟩ := caps_phase45_pair_profile width rows hc base hb
  simpa only [p.vval,p.ccut] using p.reduced.2.1

private theorem head_carry_formula (j a : Nat) (h : j+a=1) : (4+5*j)+5*a=9 := by omega

theorem caps_phase45_head_carry
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    headDigit (rows.getD (base+45) [])+
      5*highCarryAt (rows.getD (base+45) []) (scalarCarry (base+45)) 2=9 := by
  obtain ⟨j,v,a,b,c,d,p⟩ := caps_phase45_pair_profile width rows hc base hb
  rw [p.hval,←p.acut]
  exact head_carry_formula j.val a.val p.reduced.1

private theorem early_head (v a c : Nat) (q42 q43 q44 q45 : List Nat)
    (p : Terminal41PairFuture.RegularProfile v a c q42 q43 q44 q45) :
    headDigit q45=4+5*c := by
  rcases p with ⟨_,hc,_,_,_,hq⟩ | ⟨_,hc,_,_,_,hq⟩
  · rw [hq,hc]; rfl
  · rw [hq,hc]; rfl

private theorem complement (c a : Nat) (h : (4+5*c)+5*a=9) : c+a=1 := by omega

theorem caps_phase45_cut2_complement_phase43
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    highCarryAt (rows.getD (base+43) []) (scalarCarry (base+43)) 2+
      highCarryAt (rows.getD (base+45) []) (scalarCarry (base+45)) 2=1 := by
  obtain ⟨v,a,b,c,d,p⟩ := Terminal41PairFuture.caps_phase41_pair_profile width rows hc base hb
  have hh : headDigit (rows.getD (base+45) [])=
      4+5*highCarryAt (rows.getD (base+43) []) (scalarCarry (base+43)) 2 := by
    have eq := early_head v.val a.val c.val _ _ _ _ p.reduced
    simpa only [take_head _ 1 (by decide),p.ccut] using eq
  have eq := caps_phase45_head_carry width rows hc base hb
  rw [hh] at eq
  exact complement _ _ eq

#print axioms caps_phase45_pair_profile
#print axioms caps_phase45_second_formula
#print axioms caps_phase45_head_carry
#print axioms caps_phase45_cut2_complement_phase43
end W20ScalarT240.Terminal45PairFuture
