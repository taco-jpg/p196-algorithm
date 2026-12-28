import P196.W20ScalarT240.Terminal13FifteenSeventhAlgebra
import P196.W20ScalarT240.Terminal13HighResidualActual
import P196.W20ScalarT240.Terminal17FifteenReduced
import P196.W20ScalarT240.Terminal11LowWidthExtension

namespace W20ScalarT240.Terminal13FifteenSeventh
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base phase : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hp : phase≤16) : base+phase<240 := by
  omega

private theorem index_six (width : Nat) (hw : 7≤width) : 6<width := by omega
private theorem zero_upper (r c : Nat) (h : (r+c)/10=0) : r≤9 := by omega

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

private theorem source_index (x a c : Nat)
    (p : (x=13 ∧ a=1 ∧ c=0) ∨ (x=18 ∧ a=0 ∧ c=0)) :
    ∃ i : Fin 2, x=13+5*i.val ∧ a=1-i.val := by
  rcases p with ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩
  · exact ⟨0,rfl,rfl⟩
  · exact ⟨1,rfl,rfl⟩

private theorem allowed_middle (v a : Nat)
    (p : Terminal17FifteenReduced.SixthPairs v a)
    (lo : 13≤v) (hi : v≤17) : (v=14 ∨ v=15) ∧ a=1 := by
  have choices : (v=3 ∧ a=0) ∨ (v=3 ∧ a=1) ∨ (v=7 ∧ a=1) ∨
      (v=8 ∧ a=0) ∨ (v=10 ∧ a=0) ∨ (v=14 ∧ a=1) ∨
      (v=11 ∧ a=0) ∨ (v=15 ∧ a=1) ∨ (v=18 ∧ a=1) := by
    simpa only [Terminal17FifteenReduced.SixthPairs,List.mem_cons,
      List.mem_singleton,List.not_mem_nil,or_false,Prod.mk.injEq] using p
  omega

private theorem outer_zero_conflict (x a : Nat)
    (middle : x=14 ∨ x=15)
    (outer : (x=3 ∧ a=0) ∨ (x=3 ∧ a=1) ∨
      (x=7 ∧ a=1) ∨ (x=8 ∧ a=0)) : False := by omega

private theorem outer_two_conflict (x : Nat)
    (middle : x=14 ∨ x=15) (outer : x=18) : False := by omega

structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (i : Fin 2) (y : Fin 19) (e b c d : Fin 2) : Prop where
  prior : ∃ x Y : Fin 19, ∃ A B C D E F : Fin 2,
    Terminal13HighResidual.ActualProfile rows base
      x.val Y.val A.val B.val C.val D.val E.val F.val
  source : (rows.getD (base+13) []).getD 5 0=13+5*i.val
  sourceCut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1-i.val
  yval : y.val=(rows.getD (base+13) []).getD 6 0
  ecut : e.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 7
  bcut : b.val=highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 7
  ccut : c.val=highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 7
  dcut : d.val=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 7
  q14 : (rows.getD (base+14) []).take 7=row14 i y e
  q15 : (rows.getD (base+15) []).take 7=row15 i y e b
  q16 : (rows.getD (base+16) []).take 7=
    [17,2,14,3,8,7,next16 ((row15 i y e b).getD 6 0) c.val]
  q17 : (rows.getD (base+17) []).take 6=
    [10,7,8,11,15,next17 ((row15 i y e b).getD 6 0) c.val d.val]
  gate13 : (y.val+e.val)/10=1-i.val
  gate15 : ((row15 i y e b).getD 6 0+c.val)/10=0
  cut17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6=1
  selected : LateSelection ((rows.getD (base+15) []).getD 6 0)
    (highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 7)
    ((rows.getD (base+16) []).getD 6 0) ((rows.getD (base+17) []).getD 5 0)

theorem caps_low11_high13_fifteen_seventh_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=15) :
    ∃ i : Fin 2, ∃ y : Fin 19, ∃ e b c d : Fin 2,
      ActualProfile rows base i y e b c d := by
  have hw7 := Terminal11LowWidthExtension.caps_low11_high13_width_seven
    width rows hc base hb k11 hentry h13one
  have prior := Terminal13HighResidual.caps_low11_high13_residual_profile
    width rows hc base hb k11 hentry h13one
  have retained_prior := prior
  obtain ⟨X,Y,A,B0,C0,D0,E,F,p⟩ := prior
  have source15 := Terminal13HighResidual.source_fifteen _ _ _ _ _ p.selected hv
  have images := Terminal13HighResidual.fifteen_images X.val A B0 C0 D0 source15
  obtain ⟨i,ix,ia⟩ := source_index X.val A.val C0.val source15
  have gate13 : (Y.val+E.val)/10=1-i.val := p.original.seventh_link.symm.trans ia
  have q14 : (rows.getD (base+14) []).take 7=row14 i Y E := by
    change (rows.getD (base+14) []).take 7=
      [17,12,12,17,5,8+9*i.val,(Y.val+1)%10+(Y.val+E.val)%10]
    rw [←source_fourteen_sixth i,←ix,←ia]
    exact p.original.q14seven
  obtain ⟨B,BB,forward14⟩ := caps_forward_prefix width rows hc base hb
    14 (by decide) 7 (by decide) hw7 7 (by decide)
  have bcut : B.val=highCarryAt (rows.getD (base+14) [])
      (scalarCarry (base+14)) 7 := BB
  have q15 : (rows.getD (base+15) []).take 7=row15 i Y E B := by
    change (rows.getD (base+15) []).take 7=
      (step 14 ((rows.getD (base+14) []).take 7) B.val).take 7 at forward14
    simpa only [q14,row15] using forward14
  let r := (row15 i Y E B).getD 6 0
  have early := early_rows_lower i Y E B gate13
  have q15literal : (rows.getD (base+15) []).take 7=[8,11,6,11,13,13,r] :=
    q15.trans early.1
  have value15 : (rows.getD (base+15) []).getD 6 0=r :=
    take_value (rows.getD (base+15) []) [8,11,6,11,13,13,r]
      7 6 (by decide) q15literal
  obtain ⟨C,CC,forward15⟩ := caps_forward_prefix width rows hc base hb
    15 (by decide) 7 (by decide) hw7 7 (by decide)
  have ccut : C.val=highCarryAt (rows.getD (base+15) [])
      (scalarCarry (base+15)) 7 := CC
  have edge15 := actual_edge width rows hc (base+15) (phase_lt base 15 hb (by decide))
  have length15 := (edge_ports width (base+15) _ _ edge15).1
  have index15 : 6<(rows.getD (base+15) []).length := by
    rw [length15]
    exact index_six width hw7
  have rec15 := highCarryAt_eq (rows.getD (base+15) []) (scalarCarry (base+15)) 6 index15
  rw [value15,←ccut] at rec15
  have cut15zero : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0 :=
    p.original.ccut.symm.trans images.1
  have gate15 : (r+C.val)/10=0 := rec15.symm.trans cut15zero
  let R : Fin 10 := ⟨r,Nat.lt_succ_of_le (zero_upper r C.val gate15)⟩
  obtain ⟨D,DD,forward16⟩ := caps_forward_prefix width rows hc base hb
    16 (by decide) 7 (by decide) hw7 6 (by decide)
  have dcut : D.val=highCarryAt (rows.getD (base+16) [])
      (scalarCarry (base+16)) 7 := DD
  have late := late_rows_bounds R C D early.2.1 gate15
  have step15r : step 15 [8,11,6,11,13,13,r] C.val=
      [17,2,14,3,8,7,next16 r C.val] := late.1
  have step16r : step 16 [17,2,14,3,8,7,next16 r C.val] D.val=
      [10,7,8,11,15,next17 r C.val D.val] := late.2.1
  have q16 : (rows.getD (base+16) []).take 7=
      [17,2,14,3,8,7,next16 r C.val] := by
    change (rows.getD (base+16) []).take 7=
      (step 15 ((rows.getD (base+15) []).take 7) C.val).take 7 at forward15
    simpa only [q15literal,step15r] using forward15
  have q17 : (rows.getD (base+17) []).take 6=
      [10,7,8,11,15,next17 r C.val D.val] := by
    change (rows.getD (base+17) []).take 6=
      (step 16 ((rows.getD (base+16) []).take 7) D.val).take 6 at forward16
    simpa only [q16,step16r] using forward16
  have value16 : (rows.getD (base+16) []).getD 6 0=next16 r C.val :=
    take_value _ _ 7 6 (by decide) q16
  have value17 : (rows.getD (base+17) []).getD 5 0=next17 r C.val D.val :=
    take_value _ _ 6 5 (by decide) q17
  have allowed := Terminal17FifteenReduced.caps_low11_high13_fifteen_sixth_pairs
    width rows hc base hb k11 hentry h13one hv
  rw [value17] at allowed
  have picked := allowed_middle _ _ allowed late.2.2.1 late.2.2.2
  have selected := late_selection R C D early.2.1 gate15 picked.1
  refine ⟨i,Y,E,B,C,D,{
    prior := retained_prior
    source := p.original.xval.symm.trans ix
    sourceCut := p.original.acut.symm.trans ia
    yval := p.original.yval
    ecut := p.original.ecut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    q14 := q14
    q15 := q15
    q16 := q16
    q17 := q17
    gate13 := gate13
    gate15 := gate15
    cut17 := picked.2
    selected := ?_
  }⟩
  rw [value15,←ccut,value16,value17]
  exact selected

theorem caps_low11_high13_fifteen_sixth_fourteen_or_fifteen
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=15) :
    ((rows.getD (base+17) []).getD 5 0=14 ∨
      (rows.getD (base+17) []).getD 5 0=15) ∧
    highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6=1 := by
  obtain ⟨i,y,e,b,c,d,p⟩ :=
    caps_low11_high13_fifteen_seventh_profile width rows hc base hb k11 hentry h13one hv
  refine ⟨?_,p.cut17⟩
  rcases p.selected with h | h
  · exact Or.inl h.2.2.2
  · exact Or.inr h.2.2.2

theorem caps_low11_high13_fifteen_middle_route
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=15) :
    (rows.getD (base+21) []).take 4=[9,5,13,7] := by
  have selected := (caps_low11_high13_fifteen_sixth_fourteen_or_fifteen
    width rows hc base hb k11 hentry h13one hv).1
  obtain ⟨r,x,t,a,b,c,d,e,f,g,h,p,refined⟩ :=
    Terminal17FifteenReduced.caps_low11_high13_fifteen_refined_profile
      width rows hc base hb k11 hentry h13one hv
  have middle : x.val=14 ∨ x.val=15 := by
    simpa only [p.original.xval] using selected
  rcases refined with zero | mid | two
  · have cover := Terminal17FifteenOuter.zero_cases_cover _ _ _ _ _ _ zero.2.selection
    exact (outer_zero_conflict _ _ middle cover).elim
  · simpa only [mid.1] using p.coarse.row21
  · exact (outer_two_conflict _ middle two.2.sixth).elim

#print axioms caps_low11_high13_fifteen_seventh_profile
#print axioms caps_low11_high13_fifteen_sixth_fourteen_or_fifteen
#print axioms caps_low11_high13_fifteen_middle_route
end W20ScalarT240.Terminal13FifteenSeventh
