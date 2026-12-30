import P196.W20ScalarT240.Terminal13TwelveSixthAlgebra
import P196.W20ScalarT240.Terminal13LowFifthEight
import P196.W20ScalarT240.Terminal13LowFifthActual

namespace W20ScalarT240.Terminal13TwelveSixth
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base phase : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hp : phase≤17) : base+phase<240 := by
  omega

private theorem width_bounds (width : Nat) (hw : 7≤width) :
    6≤width ∧ 5≤width ∧ 5<width ∧ 6<width ∧ 4<width := by
  omega

private theorem two_mod_bound (u v : Nat) : u%10+v%10≤18 := by
  omega

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

private theorem take_succ_getD (q : List Nat) (n : Nat) (hn : n<q.length) :
    q.take (n+1)=q.take n ++ [q.getD n 0] := by
  induction q generalizing n with
  | nil => simp at hn
  | cons z zs ih =>
    cases n with
    | zero => rfl
    | succ n =>
      exact congrArg (fun p : List Nat => z::p)
        (ih n (by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hn))

private theorem profile_twelve_cut
    (k v a b c d e : Nat) (q14 q15 q16 q17 : List Nat)
    (hv : v=12)
    (p : Terminal13LowFifth.Profile k v a b c d e q14 q15 q16 q17) :
    c=1 := by
  rcases p with p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p <;> omega

private theorem caps_high13_cut15
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (q13 : (rows.getD (base+13) []).take 5=[8,6,6,8,12]) :
    highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 5=1 := by
  obtain ⟨k,v,a,b,c,d,e,_kk,vv,_aa,_bb,cc,_dd,_ee,_q13,p⟩ :=
    Terminal13LowFifth.caps_phase13_low_fifth_profile width rows hc base hb hw k11 hentry
  have cell : ((rows.getD (base+13) []).take 5).getD 4 0=12 :=
    congrArg (fun q : List Nat => q.getD 4 0) q13
  rw [take_getD _ 5 4 (by decide)] at cell
  have vp : v.val=12 := vv.trans cell
  exact cc.symm.trans (profile_twelve_cut k.val v.val a.val b.val c.val d.val e.val
    _ _ _ _ vp p)

/-- Every carry is the actual omitted suffix of the same row sequence.
No cut6 bit, cut7 bit, or phase17 cut5 bit is identified with another. -/
structure ActualProfile (rows : List (List Nat)) (base x y a b c d e f : Nat) : Prop where
  xval : x=(rows.getD (base+13) []).getD 5 0
  yval : y=(rows.getD (base+13) []).getD 6 0
  acut : a=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6
  bcut : b=highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 6
  ccut : c=highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6
  dcut : d=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 6
  ecut : e=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 7
  fcut : f=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 5
  q13six : (rows.getD (base+13) []).take 6=[8,6,6,8,12,x]
  q13seven : (rows.getD (base+13) []).take 7=[8,6,6,8,12,x,y]
  q14six : (rows.getD (base+14) []).take 6=[17,12,12,17,5,sixth14 x a]
  q14seven : (rows.getD (base+14) []).take 7=
    [17,12,12,17,5,sixth14 x a,(y+1)%10+(y+e)%10]
  q15six : (rows.getD (base+15) []).take 6=[8,11,6,11,13,sixth15 x a b]
  q16six : (rows.getD (base+16) []).take 6=[17,2,14,3,8,sixth16 x a b c]
  q17five : (rows.getD (base+17) []).take 5=[10,7,8,11,fifth17 x a b c d]
  gate13 : (x+a)/10=1
  gate15 : (sixth15 x a b+c)/10=1
  seventh_link : a=(y+e)/10
  late_cut : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 4=
    (fifth17 x a b c d+f)/10

theorem caps_high13_sixth_seventh_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1) :
    ∃ x y : Fin 19, ∃ a b c d e f : Fin 2,
      ActualProfile rows base x.val y.val a.val b.val c.val d.val e.val f.val := by
  have hw7 := Terminal11LowWidthExtension.caps_low11_high13_width_seven
    width rows hc base hb k11 hentry h13one
  obtain ⟨hw6,hw5,lt5,lt6,lt4⟩ := width_bounds width hw7
  have twelve := Terminal13LowFifthEight.caps_low11_high13_twelve
    width rows hc base hb k11 hentry h13one
  have cut15 := caps_high13_cut15 width rows hc base hb hw5 k11 hentry twelve.1
  have ports13 := edge_ports width (base+13) _ _
    (actual_edge width rows hc _ (phase_lt base 13 hb (by decide)))
  have ports15 := edge_ports width (base+15) _ _
    (actual_edge width rows hc _ (phase_lt base 15 hb (by decide)))
  have ports17 := edge_ports width (base+17) _ _
    (actual_edge width rows hc _ (phase_lt base 17 hb (by decide)))
  let x := (rows.getD (base+13) []).getD 5 0
  let y := (rows.getD (base+13) []).getD 6 0
  have q13six : (rows.getD (base+13) []).take 6=[8,6,6,8,12,x] := by
    calc
      _ = (rows.getD (base+13) []).take 5 ++ [x] :=
        take_succ_getD _ 5 (by rw [ports13.1]; exact lt5)
      _ = [8,6,6,8,12,x] :=
        congrArg (fun q : List Nat => q ++ [x]) twelve.1
  have q13seven : (rows.getD (base+13) []).take 7=[8,6,6,8,12,x,y] := by
    calc
      _ = (rows.getD (base+13) []).take 6 ++ [y] :=
        take_succ_getD _ 6 (by rw [ports13.1]; exact lt6)
      _ = [8,6,6,8,12,x,y] :=
        congrArg (fun q : List Nat => q ++ [y]) q13six
  have xb : x≤18 := ports13.2.2.1 x (List.mem_of_mem_take (by rw [q13six]; simp))
  have yb : y≤18 := ports13.2.2.1 y (List.mem_of_mem_take (by rw [q13seven]; simp))
  let X : Fin 19 := ⟨x,Nat.lt_succ_of_le xb⟩
  let Y : Fin 19 := ⟨y,Nat.lt_succ_of_le yb⟩
  obtain ⟨a,aa,e13⟩ := caps_forward_prefix width rows hc base hb
    13 (by decide) 6 (by decide) hw6 6 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6 := aa
  have rec13 := highCarryAt_eq (rows.getD (base+13) []) (scalarCarry (base+13))
    5 (by rw [ports13.1]; exact lt5)
  rw [←acut] at rec13
  have gate13 : (X.val+a.val)/10=1 := rec13.symm.trans twelve.2
  have q14six : (rows.getD (base+14) []).take 6=[17,12,12,17,5,sixth14 X.val a.val] := by
    change (rows.getD (base+14) []).take 6=
      (step 13 ((rows.getD (base+13) []).take 6) a.val).take 6 at e13
    have step13 : step 13 [8,6,6,8,12,x] a.val=
        [17,12,12,17,5,sixth14 x a.val] :=
      step_thirteen_six x a.val gate13
    simpa only [q13six,step13] using e13
  obtain ⟨b,ba,e14⟩ := caps_forward_prefix width rows hc base hb
    14 (by decide) 6 (by decide) hw6 6 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 6 := ba
  have q15six : (rows.getD (base+15) []).take 6=[8,11,6,11,13,sixth15 X.val a.val b.val] := by
    change (rows.getD (base+15) []).take 6=
      (step 14 ((rows.getD (base+14) []).take 6) b.val).take 6 at e14
    have sb : sixth14 X.val a.val≤18 := two_mod_bound (X.val+1) (X.val+a.val)
    simpa only [q14six,step_fourteen_six _ b.val sb (Nat.le_of_lt_succ b.isLt)]
      using e14
  obtain ⟨c,ca,e15⟩ := caps_forward_prefix width rows hc base hb
    15 (by decide) 6 (by decide) hw6 6 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6 := ca
  have rec15 := highCarryAt_eq (rows.getD (base+15) []) (scalarCarry (base+15))
    5 (by rw [ports15.1]; exact lt5)
  have cell15 : ((rows.getD (base+15) []).take 6).getD 5 0=sixth15 X.val a.val b.val :=
    congrArg (fun q : List Nat => q.getD 5 0) q15six
  rw [take_getD _ 6 5 (by decide)] at cell15
  rw [cell15,←ccut] at rec15
  have gate15 : (sixth15 X.val a.val b.val+c.val)/10=1 := rec15.symm.trans cut15
  have q16six : (rows.getD (base+16) []).take 6=[17,2,14,3,8,sixth16 X.val a.val b.val c.val] := by
    change (rows.getD (base+16) []).take 6=
      (step 15 ((rows.getD (base+15) []).take 6) c.val).take 6 at e15
    simpa only [q15six,step_fifteen_six _ c.val gate15] using e15
  obtain ⟨d,da,e16⟩ := caps_forward_prefix width rows hc base hb
    16 (by decide) 6 (by decide) hw6 5 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 6 := da
  have q17five : (rows.getD (base+17) []).take 5=[10,7,8,11,fifth17 X.val a.val b.val c.val d.val] := by
    change (rows.getD (base+17) []).take 5=
      (step 16 ((rows.getD (base+16) []).take 6) d.val).take 5 at e16
    have ub : sixth16 X.val a.val b.val c.val≤18 :=
      two_mod_bound (sixth15 X.val a.val b.val+1) (sixth15 X.val a.val b.val+c.val)
    simpa only [q16six,step_sixteen_six _ d.val ub (Nat.le_of_lt_succ d.isLt)]
      using e16
  obtain ⟨e,ea,e13seven⟩ := caps_forward_prefix width rows hc base hb
    13 (by decide) 7 (by decide) hw7 7 (by decide)
  have ecut : e.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 7 := ea
  have rec7 := highCarryAt_eq (rows.getD (base+13) []) (scalarCarry (base+13))
    6 (by rw [ports13.1]; exact lt6)
  rw [←ecut] at rec7
  have link : a.val=(Y.val+e.val)/10 := acut.trans rec7
  have selected := sixth_selection X.val a.val b.val c.val
    (Nat.le_of_lt_succ X.isLt) (Nat.le_of_lt_succ a.isLt)
    (Nat.le_of_lt_succ b.isLt) (Nat.le_of_lt_succ c.isLt) gate13 gate15
  have q14seven : (rows.getD (base+14) []).take 7=
      [17,12,12,17,5,sixth14 X.val a.val,(Y.val+1)%10+(Y.val+e.val)%10] := by
    change (rows.getD (base+14) []).take 7=
      (step 13 ((rows.getD (base+13) []).take 7) e.val).take 7 at e13seven
    have step13seven : step 13 [8,6,6,8,12,x,y] e.val=
        [17,12,12,17,5,sixth14 x a.val,(y+1)%10+(y+e.val)%10] :=
      step_thirteen_seven x y a.val e.val
        selected.1 (Nat.le_of_lt_succ X.isLt) gate13 link
    simpa only [q13seven,step13seven] using e13seven
  let f0 := highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 5
  have fb : f0≤1 := ports17.2.2.2.2.1 5
  let F : Fin 2 := ⟨f0,Nat.lt_succ_of_le fb⟩
  have fcut : F.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 5 := rfl
  have latecut := highCarryAt_eq (rows.getD (base+17) []) (scalarCarry (base+17))
    4 (by rw [ports17.1]; exact lt4)
  have cell17 : ((rows.getD (base+17) []).take 5).getD 4 0=
      fifth17 X.val a.val b.val c.val d.val :=
    congrArg (fun q : List Nat => q.getD 4 0) q17five
  rw [take_getD _ 5 4 (by decide)] at cell17
  rw [cell17,←fcut] at latecut
  exact ⟨X,Y,a,b,c,d,e,F,{
    xval := rfl
    yval := rfl
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    ecut := ecut
    fcut := fcut
    q13six := q13six
    q13seven := q13seven
    q14six := q14six
    q14seven := q14seven
    q15six := q15six
    q16six := q16six
    q17five := q17five
    gate13 := gate13
    gate15 := gate15
    seventh_link := link
    late_cut := latecut }⟩

private theorem actual_fifth_cell
    (rows : List (List Nat)) (base x y a b c d e f : Nat)
    (p : ActualProfile rows base x y a b c d e f) :
    (rows.getD (base+17) []).getD 4 0=fifth17 x a b c d := by
  have cell : ((rows.getD (base+17) []).take 5).getD 4 0=fifth17 x a b c d :=
    congrArg (fun q : List Nat => q.getD 4 0) p.q17five
  exact (take_getD _ 5 4 (by decide)).symm.trans cell

theorem caps_high13_phase17_fifth_lower
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1) :
    8≤(rows.getD (base+17) []).getD 4 0 := by
  obtain ⟨x,y,a,b,c,d,e,f,p⟩ :=
    caps_high13_sixth_seventh_profile width rows hc base hb k11 hentry h13one
  rw [actual_fifth_cell rows base x.val y.val a.val b.val c.val d.val e.val f.val p]
  exact fifth17_lower x.val a.val b.val c.val d.val

theorem caps_high13_sixth_cover
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1) :
    let x := (rows.getD (base+13) []).getD 5 0
    x=11 ∨ x=12 ∨ x=13 ∨ x=14 ∨ x=16 ∨ x=17 ∨ x=18 := by
  obtain ⟨x,y,a,b,c,d,e,f,p⟩ :=
    caps_high13_sixth_seventh_profile width rows hc base hb k11 hentry h13one
  simpa only [p.xval] using
    sixth_value_cover x.val a.val b.val c.val
      (Nat.le_of_lt_succ x.isLt) (Nat.le_of_lt_succ a.isLt)
      (Nat.le_of_lt_succ b.isLt) (Nat.le_of_lt_succ c.isLt) p.gate13 p.gate15

theorem caps_high13_seventh_bounds
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1) :
    ((rows.getD (base+13) []).getD 5 0=11 →
      9≤(rows.getD (base+13) []).getD 6 0) ∧
    ((rows.getD (base+13) []).getD 5 0=14 →
      (rows.getD (base+13) []).getD 6 0≤9) := by
  obtain ⟨x,y,a,b,c,d,e,f,p⟩ :=
    caps_high13_sixth_seventh_profile width rows hc base hb k11 hentry h13one
  simpa only [p.xval,p.yval] using
    seventh_cell_restriction x.val y.val a.val b.val c.val e.val
      (Nat.le_of_lt_succ x.isLt) (Nat.le_of_lt_succ a.isLt)
      (Nat.le_of_lt_succ b.isLt) (Nat.le_of_lt_succ c.isLt)
      (Nat.le_of_lt_succ e.isLt) p.gate13 p.gate15 p.seventh_link

theorem caps_high13_small_source_late_zero
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (small : (rows.getD (base+13) []).getD 5 0=11 ∨
      ((rows.getD (base+13) []).getD 5 0=16 ∧
      highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)) :
    (rows.getD (base+17) []).getD 4 0=8 ∧
    highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 4=0 := by
  obtain ⟨x,y,a,b,c,d,e,f,p⟩ :=
    caps_high13_sixth_seventh_profile width rows hc base hb k11 hentry h13one
  have hs : x.val=11 ∨ (x.val=16 ∧ a.val=0) := by
    simpa only [p.xval,p.acut] using small
  have result := small_sixth_late_zero x.val a.val b.val c.val d.val f.val
    (Nat.le_of_lt_succ x.isLt) (Nat.le_of_lt_succ a.isLt)
    (Nat.le_of_lt_succ b.isLt) (Nat.le_of_lt_succ c.isLt)
    (Nat.le_of_lt_succ d.isLt) (Nat.le_of_lt_succ f.isLt)
    p.gate13 p.gate15 hs
  exact ⟨(actual_fifth_cell rows base x.val y.val a.val b.val c.val d.val e.val f.val p).trans result.1,
    p.late_cut.trans result.2⟩

theorem caps_high13_middle_source_late_one
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (middle : (rows.getD (base+13) []).getD 5 0=13 ∨
      (rows.getD (base+13) []).getD 5 0=17) :
    11≤(rows.getD (base+17) []).getD 4 0 ∧
    (rows.getD (base+17) []).getD 4 0≤16 ∧
    highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 4=1 := by
  obtain ⟨x,y,a,b,c,d,e,f,p⟩ :=
    caps_high13_sixth_seventh_profile width rows hc base hb k11 hentry h13one
  have hm : x.val=13 ∨ x.val=17 := by simpa only [p.xval] using middle
  have result := middle_sixth_late_one x.val a.val b.val c.val d.val f.val
    (Nat.le_of_lt_succ a.isLt) (Nat.le_of_lt_succ b.isLt)
    (Nat.le_of_lt_succ c.isLt) (Nat.le_of_lt_succ d.isLt)
    (Nat.le_of_lt_succ f.isLt) hm
  have cell := actual_fifth_cell rows base x.val y.val a.val b.val c.val d.val e.val f.val p
  refine ⟨?_,?_,p.late_cut.trans result.2.2⟩
  · rw [cell]
    exact result.1
  · rw [cell]
    exact result.2.1

#print axioms caps_high13_sixth_seventh_profile
#print axioms caps_high13_phase17_fifth_lower
#print axioms caps_high13_sixth_cover
#print axioms caps_high13_seventh_bounds
#print axioms caps_high13_small_source_late_zero
#print axioms caps_high13_middle_source_late_one
end W20ScalarT240.Terminal13TwelveSixth
