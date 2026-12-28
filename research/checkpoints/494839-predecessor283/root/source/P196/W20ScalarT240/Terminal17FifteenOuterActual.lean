import P196.W20ScalarT240.Terminal17FifteenOuterAlgebra
import P196.W20ScalarT240.Terminal17FifteenFutureActual

namespace W20ScalarT240.Terminal17FifteenOuter
open ColumnNormalization ExceptionalPrefix Terminal76Boundary Terminal17FifteenFuture
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem route_zero (r : Fin 3) (h : 6+r.val=6) : r=0 := by
  apply Fin.ext
  omega

private theorem route_two (r : Fin 3) (h : 6+r.val=8) : r=2 := by
  apply Fin.ext
  omega

structure ZeroRefinement (rows : List (List Nat)) (base : Nat)
    (x t : Fin 19) (a c d e g : Fin 2) : Prop where
  selection : ZeroCases x.val a.val c.val d.val t.val e.val
  last_carry : g.val=1
  tail : ZeroTail t.val e.val
    ((rows.getD (base+23) []).take 5) ((rows.getD (base+24) []).take 5)
    ((rows.getD (base+25) []).take 4)

structure TwoRefinement (rows : List (List Nat)) (base : Nat)
    (x t : Fin 19) (a c e f g h : Fin 2) : Prop where
  sixth : x.val=18
  source_carry : a.val=1
  carry_selection : (c.val=0 ∧ t.val=9 ∧ e.val=1 ∧ f.val=1) ∨
    (c.val=1 ∧ t.val=10 ∧ e.val=0)
  last23 : g.val=0
  last24 : h.val=1
  row23 : (rows.getD (base+23) []).take 5=[16,11,8,15,9]
  row24 : (rows.getD (base+24) []).take 5=[14,3,18,10,9]
  row25 : (rows.getD (base+25) []).take 4=[8,12,10,1]
  cut25 : highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 4=0
  cut27 : highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 4=0
  row26 : (rows.getD (base+26) []).take 4=[17,5,1,3]
  row27 : (rows.getD (base+27) []).take 4=[14,13,6,4]
  row28 : (rows.getD (base+28) []).take 4=[9,7,13,8]
  row29 : (rows.getD (base+29) []).take 3=[17,11,12]

theorem profile_zero_refinement (rows : List (List Nat)) (base : Nat)
    (x t : Fin 19) (a b c d e f g h : Fin 2)
    (p : ActualProfile rows base 0 x t a b c d e f g h) :
    ZeroRefinement rows base x t a c d e g := by
  have inlet17 : highCarryAt (rows.getD (base+17) [])
      (scalarCarry (base+17)) 5=0 := p.coarse.source17
  have inlet19 : highCarryAt (rows.getD (base+19) [])
      (scalarCarry (base+19)) 5=1 := p.coarse.middle19
  have gate17 : (x.val+a.val)/10=0 := p.original.inner17.symm.trans inlet17
  have gate19 : ((Terminal17HighSixth.row19 (3 : Fin 5) x a b).getD 5 0+c.val)/10=1 :=
    p.original.inner19.symm.trans inlet19
  have val21 : (Terminal17HighSixth.row21 (3 : Fin 5) x a b c d).getD 4 0=t.val :=
    (take_value _ _ 5 4 (by decide) p.original.q21).symm.trans p.tval.symm
  have output : ZeroOutput
      ((Terminal17HighSixth.row21 (3 : Fin 5) x a b c d).getD 4 0) e.val := by
    rw [val21]
    exact zero_selection_output t.val e.val f.val g.val h.val p.selection
  have checked := zero_certificate x a b c d e gate17 gate19 output
  rw [val21] at checked
  have values := zero_cases_values x.val a.val c.val d.val t.val e.val
    (Nat.le_of_lt_succ e.isLt) checked
  have last := zero_selection_last t.val e.val f.val g.val h.val p.selection values
  have gg : g=(1 : Fin 2) := Fin.ext last
  have q24 : (rows.getD (base+24) []).take 5=tail24 0 t e f 1 := by
    simpa only [gg] using p.q24
  have q25 : (rows.getD (base+25) []).take 4=tail25 0 t e f 1 h := by
    simpa only [gg] using p.q25
  have tail : ZeroTail t.val e.val
      ((rows.getD (base+23) []).take 5) ((rows.getD (base+24) []).take 5)
      ((rows.getD (base+25) []).take 4) := by
    rw [p.q23,q24,q25]
    exact zero_tail_certificate t e f h values
  exact {
    selection := checked
    last_carry := last
    tail := tail }

theorem profile_two_refinement (rows : List (List Nat)) (base : Nat)
    (x t : Fin 19) (a b c d e f g h : Fin 2)
    (p : ActualProfile rows base 2 x t a b c d e f g h) :
    TwoRefinement rows base x t a c e f g h := by
  have inlet17 : highCarryAt (rows.getD (base+17) [])
      (scalarCarry (base+17)) 5=1 := p.coarse.source17
  have inlet19 : highCarryAt (rows.getD (base+19) [])
      (scalarCarry (base+19)) 5=1 := p.coarse.middle19
  have gate17 : (x.val+a.val)/10=1 := p.original.inner17.symm.trans inlet17
  have gate19 : ((Terminal17HighSixth.row19 (3 : Fin 5) x a b).getD 5 0+c.val)/10=1 :=
    p.original.inner19.symm.trans inlet19
  have val21 : (Terminal17HighSixth.row21 (3 : Fin 5) x a b c d).getD 4 0=t.val :=
    (take_value _ _ 5 4 (by decide) p.original.q21).symm.trans p.tval.symm
  have output : TwoOutput
      ((Terminal17HighSixth.row21 (3 : Fin 5) x a b c d).getD 4 0) e.val := by
    rw [val21]
    exact two_selection_output t.val e.val f.val g.val h.val p.selection
  have checked := two_certificate x a b c d e gate17 gate19 output
  rw [val21] at checked
  have bits := two_selection_last x.val a.val c.val t.val e.val f.val g.val h.val
    p.selection checked
  have selection : (c.val=0 ∧ t.val=9 ∧ e.val=1 ∧ f.val=1) ∨
      (c.val=1 ∧ t.val=10 ∧ e.val=0) := by
    rcases checked.2.2 with s | s
    · exact Or.inl ⟨s.1,s.2.1,s.2.2,bits.2.2.1 s.1⟩
    · exact Or.inr s
  have gg : g=(0 : Fin 2) := Fin.ext bits.1
  have hh : h=(1 : Fin 2) := Fin.ext bits.2.1
  have tail := two_tail_certificate t e f bits.2.2.2
  have q23 : (rows.getD (base+23) []).take 5=[16,11,8,15,9] :=
    p.q23.trans tail.1
  have q24 : (rows.getD (base+24) []).take 5=[14,3,18,10,9] := by
    have q := p.q24
    rw [gg] at q
    exact q.trans tail.2.1
  have q25 : (rows.getD (base+25) []).take 4=[8,12,10,1] := by
    have q := p.q25
    rw [gg,hh] at q
    exact q.trans tail.2.2
  have next : Terminal25TenFull.ActualProfile rows base := p.future
  have value : (rows.getD (base+25) []).getD 3 0=1 :=
    take_value _ _ 4 3 (by decide) q25
  obtain ⟨cut25,cut27,row26,row27,row28,row29⟩ :=
    ten_one_future _ _ _ _ _ _ _ _ next value
  exact {
    sixth := checked.1
    source_carry := checked.2.1
    carry_selection := selection
    last23 := bits.1
    last24 := bits.2.1
    row23 := q23
    row24 := q24
    row25 := q25
    cut25 := cut25
    cut27 := cut27
    row26 := row26
    row27 := row27
    row28 := row28
    row29 := row29 }

theorem caps_low11_high13_fifteen_zero_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=15)
    (v21 : (rows.getD (base+21) []).getD 3 0=6) :
    ∃ x t : Fin 19, ∃ a b c d e f g h : Fin 2,
      ActualProfile rows base 0 x t a b c d e f g h ∧
      ZeroRefinement rows base x t a c d e g := by
  obtain ⟨r,x,t,a,b,c,d,e,f,g,h,p⟩ :=
    caps_low11_high13_fifteen_profile width rows hc base hb k11 hentry h13one hv
  have value : (rows.getD (base+21) []).getD 3 0=6+r.val :=
    take_value _ _ 4 3 (by decide) p.coarse.row21
  have r0 : r=0 := route_zero r (value.symm.trans v21)
  subst r
  exact ⟨x,t,a,b,c,d,e,f,g,h,p,profile_zero_refinement rows base x t a b c d e f g h p⟩

theorem caps_low11_high13_fifteen_two_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=15)
    (v21 : (rows.getD (base+21) []).getD 3 0=8) :
    ∃ x t : Fin 19, ∃ a b c d e f g h : Fin 2,
      ActualProfile rows base 2 x t a b c d e f g h ∧
      TwoRefinement rows base x t a c e f g h := by
  obtain ⟨r,x,t,a,b,c,d,e,f,g,h,p⟩ :=
    caps_low11_high13_fifteen_profile width rows hc base hb k11 hentry h13one hv
  have value : (rows.getD (base+21) []).getD 3 0=6+r.val :=
    take_value _ _ 4 3 (by decide) p.coarse.row21
  have r2 : r=2 := route_two r (value.symm.trans v21)
  subst r
  exact ⟨x,t,a,b,c,d,e,f,g,h,p,profile_two_refinement rows base x t a b c d e f g h p⟩

theorem caps_low11_high13_fifteen_zero_tail
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=15)
    (v21 : (rows.getD (base+21) []).getD 3 0=6) :
    highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 5=1 ∧
    ZeroTail ((rows.getD (base+21) []).getD 4 0)
      (highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 5)
      ((rows.getD (base+23) []).take 5) ((rows.getD (base+24) []).take 5)
      ((rows.getD (base+25) []).take 4) := by
  obtain ⟨x,t,a,b,c,d,e,f,g,h,p,q⟩ :=
    caps_low11_high13_fifteen_zero_profile width rows hc base hb k11 hentry h13one hv v21
  exact ⟨p.gcut.symm.trans q.last_carry,
    by simpa only [p.tval,p.original.ecut] using q.tail⟩

theorem caps_low11_high13_fifteen_two_future
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=15)
    (v21 : (rows.getD (base+21) []).getD 3 0=8) :
    (rows.getD (base+17) []).getD 5 0=18 ∧
    highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6=1 ∧
    highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 5=0 ∧
    highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 5=1 ∧
    highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 4=0 ∧
    (rows.getD (base+25) []).take 4=[8,12,10,1] ∧
    (rows.getD (base+29) []).take 3=[17,11,12] := by
  obtain ⟨x,t,a,b,c,d,e,f,g,h,p,q⟩ :=
    caps_low11_high13_fifteen_two_profile width rows hc base hb k11 hentry h13one hv v21
  exact ⟨p.original.xval.symm.trans q.sixth,
    p.original.acut.symm.trans q.source_carry,
    p.gcut.symm.trans q.last23,p.hcut.symm.trans q.last24,
    q.cut25,q.row25,q.row29⟩

theorem caps_low11_high13_fifteen_outer_sixth
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=15)
    (v21 : (rows.getD (base+21) []).getD 3 0=6 ∨
      (rows.getD (base+21) []).getD 3 0=8) :
    (((rows.getD (base+17) []).getD 5 0=3 ∧
      highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6=0) ∨
     ((rows.getD (base+17) []).getD 5 0=3 ∧
      highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6=1) ∨
     ((rows.getD (base+17) []).getD 5 0=7 ∧
      highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6=1) ∨
     ((rows.getD (base+17) []).getD 5 0=8 ∧
      highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6=0) ∨
     ((rows.getD (base+17) []).getD 5 0=18 ∧
      highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6=1)) := by
  rcases v21 with v | v
  · obtain ⟨x,t,a,b,c,d,e,f,g,h,p,q⟩ :=
      caps_low11_high13_fifteen_zero_profile width rows hc base hb k11 hentry h13one hv v
    have cover := zero_cases_cover x.val a.val c.val d.val t.val e.val q.selection
    rcases cover with s | s | s | s
    · exact Or.inl ⟨p.original.xval.symm.trans s.1,p.original.acut.symm.trans s.2⟩
    · exact Or.inr (Or.inl ⟨p.original.xval.symm.trans s.1,p.original.acut.symm.trans s.2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨p.original.xval.symm.trans s.1,p.original.acut.symm.trans s.2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        ⟨p.original.xval.symm.trans s.1,p.original.acut.symm.trans s.2⟩)))
  · obtain ⟨x,t,a,b,c,d,e,f,g,h,p,q⟩ :=
      caps_low11_high13_fifteen_two_profile width rows hc base hb k11 hentry h13one hv v
    exact Or.inr (Or.inr (Or.inr (Or.inr
      ⟨p.original.xval.symm.trans q.sixth,p.original.acut.symm.trans q.source_carry⟩)))

#print axioms profile_zero_refinement
#print axioms profile_two_refinement
#print axioms caps_low11_high13_fifteen_zero_profile
#print axioms caps_low11_high13_fifteen_two_profile
#print axioms caps_low11_high13_fifteen_zero_tail
#print axioms caps_low11_high13_fifteen_two_future
#print axioms caps_low11_high13_fifteen_outer_sixth
end W20ScalarT240.Terminal17FifteenOuter
