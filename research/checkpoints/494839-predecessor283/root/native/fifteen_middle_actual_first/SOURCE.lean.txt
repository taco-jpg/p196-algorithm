import P196.W20ScalarT240.Terminal17FifteenMiddleAlgebra
import P196.W20ScalarT240.Terminal17FifteenFutureActual
import P196.W20ScalarT240.ShiftedColumnDualTrap
import P196.W20ScalarT240.Terminal11LowWidthExtension

namespace W20ScalarT240.Terminal17FifteenMiddle
open ColumnNormalization ExceptionalPrefix Terminal76Boundary Terminal17FifteenFuture
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤19) : base+t<240 := by omega

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem index_lt (width n : Nat) (hn : 0<n) (hw : n≤width) :
    n-1<width := by omega

private theorem seven_lt (width : Nat) (hw : 7≤width) : 6<width := by omega

private theorem route_one (r : Fin 3) (h : 6+r.val=7) : r=1 := by
  apply Fin.ext
  omega

private theorem quotient_one_lower (n e : Nat) (he : e≤1)
    (h : (n+e)/10=1) : 9≤n := by omega

private theorem phases_eighteen (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (base+18)-1=base+17 ∧ (base+17+1)%240=base+18 ∧
    (base+18+1)%240=base+19 ∧ base+17<240 ∧ base+18<240 ∧
    clock ((base+18)-1)=0 ∧ advance ((base+18)-1)≠1 ∧
    clock (base+18)=1 ∧ advance (base+18)≠1 := by
  rcases hb with rfl | rfl | rfl <;> decide

private theorem low_eighteen (l : Nat) (hl : l≤1) :
    (norm [1,15,17,3,12,9] l).2=1 := by
  have cases : l=0 ∨ l=1 := by omega
  rcases cases with rfl | rfl <;> rfl

theorem caps_phase18_twelve_nine_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (q18 : (rows.getD (base+18) []).take 6=[1,15,17,3,12,9])
    (cut18 : highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 6=0)
    (cut19 : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 6=0) :
    False := by
  obtain ⟨prev,next17,next18,lt17,lt18,clockA,advanceA,clockB,advanceB⟩ :=
    phases_eighteen base hb
  have edgeA0 := actual_edge width rows hc (base+17) lt17
  have edgeA : edgeB width ((base+18)-1) (rows.getD (base+17) [])
      (rows.getD (base+18) [])=true := by
    simpa only [prev,next17] using edgeA0
  have edgeB0 := actual_edge width rows hc (base+18) lt18
  have edgeB' : edgeB width (base+18) (rows.getD (base+18) [])
      (rows.getD (base+19) [])=true := by
    simpa only [next18] using edgeB0
  have lo : lowCarryAt (rows.getD (base+18) [])
      (leftLow (base+18) (cut (base+18))) 6=1 := by
    change (norm ((rows.getD (base+18) []).take 6)
      (leftLow (base+18) (cut (base+18)))).2=1
    rw [q18]
    exact low_eighteen _ (leftLow_le_one _ _)
  have ports := edge_ports width (base+18) (rows.getD (base+18) [])
    (rows.getD (base+19) []) edgeB'
  have value : (rows.getD (base+18) []).getD 5 0=9 :=
    take_value _ _ 6 5 (by decide) q18
  have prevB : highDigitAt (rows.getD (base+18) [])
      (scalarCarry (base+18)) 5=9 := by
    rw [highDigitAt_eq _ _ 5 (by rw [ports.1]; exact index_lt width 6 (by decide) hw)]
    change ((rows.getD (base+18) []).getD 5 0+
      highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 6)%10=9
    rw [value,cut18]
  have nextCut : highCarryAt (rows.getD (base+19) [])
      (scalarCarry ((base+18+1)%240)) 6=0 := by
    simpa only [next18] using cut19
  exact ShiftedColumnDualTrap.shifted_no_dual_trap width (base+18)
    (rows.getD (base+17) []) (rows.getD (base+18) []) (rows.getD (base+19) [])
    edgeA edgeB' clockA advanceA clockB advanceB
    6 (by decide) hw lo cut18 nextCut prevB

theorem profile_middle_inverse
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (x t : Fin 19) (a b c d e f g h : Fin 2)
    (p : ActualProfile rows base 1 x t a b c d e f g h) :
    MiddleCases x.val a.val c.val d.val t.val e.val := by
  have inlet17 : highCarryAt (rows.getD (base+17) [])
      (scalarCarry (base+17)) 5=1 := p.coarse.source17
  have inlet19 : highCarryAt (rows.getD (base+19) [])
      (scalarCarry (base+19)) 5=0 := p.coarse.middle19
  have gate17 : (x.val+a.val)/10=1 := p.original.inner17.symm.trans inlet17
  have gate19 : ((Terminal17HighSixth.row19 (3 : Fin 5) x a b).getD 5 0+c.val)/10=0 :=
    p.original.inner19.symm.trans inlet19
  have val21 : (Terminal17HighSixth.row21 (3 : Fin 5) x a b c d).getD 4 0=t.val :=
    (take_value _ _ 5 4 (by decide) p.original.q21).symm.trans p.tval.symm
  have sharp := profile_middle_refined width rows hc base hb hw x t a b c d e f g h p
  have outputs :
      (((Terminal17HighSixth.row21 (3 : Fin 5) x a b c d).getD 4 0=7 ∧ e.val=1) ∨
       ((Terminal17HighSixth.row21 (3 : Fin 5) x a b c d).getD 4 0=3 ∧ e.val=1) ∨
       ((Terminal17HighSixth.row21 (3 : Fin 5) x a b c d).getD 4 0=8 ∧ e.val=0)) := by
    rw [val21]
    exact sharp.2
  have checked := middle_certificate x a b c d e gate17 gate19 outputs
  rw [val21] at checked
  rcases checked with good | bad
  · exact good
  · have x14 : x=14 := Fin.ext bad.1
    have a0 : a=0 := Fin.ext bad.2.1
    have q18 := p.original.q18
    rw [x14,a0,middle_bad_row] at q18
    exact (caps_phase18_twelve_nine_excluded width rows hc base hb hw q18
      (p.original.bcut.symm.trans bad.2.2.1)
      (p.original.ccut.symm.trans bad.2.2.2.1)).elim

theorem caps_low11_high13_fifteen_middle_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=15)
    (v21 : (rows.getD (base+21) []).getD 3 0=7) :
    ∃ x t : Fin 19, ∃ a b c d e f g h : Fin 2,
      ActualProfile rows base 1 x t a b c d e f g h ∧
      MiddleCases x.val a.val c.val d.val t.val e.val := by
  obtain ⟨r,x,t,a,b,c,d,e,f,g,h,p⟩ :=
    caps_low11_high13_fifteen_profile width rows hc base hb k11 hentry h13one hv
  have value : (rows.getD (base+21) []).getD 3 0=6+r.val :=
    take_value _ _ 4 3 (by decide) p.coarse.row21
  have r1 : r=1 := route_one r (value.symm.trans v21)
  subst r
  exact ⟨x,t,a,b,c,d,e,f,g,h,p,
    profile_middle_inverse width rows hc base hb
      (Terminal11LowWidthBoundary.caps_low11_width_six width rows hc base hb k11 hentry)
      x t a b c d e f g h p⟩

theorem caps_low11_high13_fifteen_middle_sixth
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=15)
    (v21 : (rows.getD (base+21) []).getD 3 0=7) :
    (((rows.getD (base+17) []).getD 5 0=10 ∧
      highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6=0) ∨
     ((rows.getD (base+17) []).getD 5 0=14 ∧
      highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6=1) ∨
     ((rows.getD (base+17) []).getD 5 0=11 ∧
      highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6=0) ∨
     ((rows.getD (base+17) []).getD 5 0=15 ∧
      highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6=1)) := by
  obtain ⟨x,t,a,b,c,d,e,f,g,h,p,selected⟩ :=
    caps_low11_high13_fifteen_middle_profile width rows hc base hb k11 hentry h13one hv v21
  have cover := middle_cases_cover x.val a.val c.val d.val t.val e.val selected
  simpa only [p.original.xval,p.original.acut] using cover

theorem caps_low11_high13_fifteen_middle_fourteen
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=15)
    (v21 : (rows.getD (base+21) []).getD 3 0=7)
    (x14 : (rows.getD (base+17) []).getD 5 0=14) :
    highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6=1 ∧
    highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 6=1 ∧
    highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 6=0 ∧
    (rows.getD (base+21) []).getD 4 0=3 ∧
    highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 5=1 ∧
    highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 5=1 := by
  obtain ⟨x,t,a,b,c,d,e,f,g,h,p,selected⟩ :=
    caps_low11_high13_fifteen_middle_profile width rows hc base hb k11 hentry h13one hv v21
  have precise := middle_fourteen_selection x.val a.val c.val d.val t.val e.val
    selected (p.original.xval.trans x14)
  have sharp := profile_middle_refined width rows hc base hb
    (Terminal11LowWidthBoundary.caps_low11_width_six width rows hc base hb k11 hentry)
    x t a b c d e f g h p
  exact ⟨p.original.acut.symm.trans precise.1,
    p.original.ccut.symm.trans precise.2.1,
    p.original.dcut.symm.trans precise.2.2.1,
    p.tval.symm.trans precise.2.2.2.1,
    p.original.ecut.symm.trans precise.2.2.2.2,
    p.gcut.symm.trans sharp.1⟩

theorem caps_low11_high13_fifteen_middle_seventh_lower
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=15)
    (v21 : (rows.getD (base+21) []).getD 3 0=7)
    (hx : (rows.getD (base+17) []).getD 5 0=14 ∨
      (rows.getD (base+17) []).getD 5 0=15) :
    9≤(rows.getD (base+17) []).getD 6 0 ∧
    ((rows.getD (base+17) []).getD 6 0+
      highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 7)/10=1 := by
  obtain ⟨x,t,a,b,c,d,e,f,g,h,p,selected⟩ :=
    caps_low11_high13_fifteen_middle_profile width rows hc base hb k11 hentry h13one hv v21
  have xx : x.val=14 ∨ x.val=15 := by
    rcases hx with s | s
    · exact Or.inl (p.original.xval.trans s)
    · exact Or.inr (p.original.xval.trans s)
  have aone := middle_large_carry x.val a.val c.val d.val t.val e.val selected xx
  have cut6 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6=1 :=
    p.original.acut.symm.trans aone
  have hw7 := Terminal11LowWidthExtension.caps_low11_high13_width_seven
    width rows hc base hb k11 hentry h13one
  have ports := edge_ports width (base+17) _ _
    (actual_edge width rows hc (base+17) (phase_lt base 17 hb (by decide)))
  have bound7 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 7≤1 :=
    ports.2.2.2.2.1 7
  have recurrence := highCarryAt_eq (rows.getD (base+17) []) (scalarCarry (base+17)) 6
    (by rw [ports.1]; exact seven_lt width hw7)
  have equation : ((rows.getD (base+17) []).getD 6 0+
      highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 7)/10=1 :=
    recurrence.symm.trans cut6
  exact ⟨quotient_one_lower _ _ bound7 equation,equation⟩

#print axioms caps_phase18_twelve_nine_excluded
#print axioms profile_middle_inverse
#print axioms caps_low11_high13_fifteen_middle_profile
#print axioms caps_low11_high13_fifteen_middle_sixth
#print axioms caps_low11_high13_fifteen_middle_fourteen
#print axioms caps_low11_high13_fifteen_middle_seventh_lower
end W20ScalarT240.Terminal17FifteenMiddle
