import Lean
import P196.W20ScalarT240.Terminal57FiveFifteenNineClosedAlgebra
import P196.W20ScalarT240.Terminal57FiveFifteenLowClosedActual
import P196.W20ScalarT240.Terminal57FiveIncoming54ConditionalActual
import P196.W20ScalarT240.Terminal57FiveNineReturnActual

namespace W20ScalarT240.Terminal57FiveFifteenNineConditionalClosed
open ExceptionalPrefix ColumnNormalization Terminal76Boundary ActualPrefixForward
open Terminal57FiveFifteenNineClosed
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196FiveFifteenNineConditionalEdge" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.actual_edge)
private abbrev actual_edge := p196FiveFifteenNineConditionalEdge

elab "p196FiveFifteenNineConditionalPhaseLt" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.phase_lt)
private abbrev phase_lt := p196FiveFifteenNineConditionalPhaseLt

elab "p196FiveFifteenNineConditionalForward" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.actual_forward)
private abbrev actual_forward := p196FiveFifteenNineConditionalForward

elab "p196FiveFifteenNineConditionalValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.take_value)
private abbrev take_value := p196FiveFifteenNineConditionalValue

elab "p196FiveFifteenNineConditionalTakeSucc" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.take_succ_getD)
private abbrev take_succ_getD := p196FiveFifteenNineConditionalTakeSucc

elab "p196FiveFifteenNineConditionalScalar56" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.scalar56_values)
private abbrev scalar56_values := p196FiveFifteenNineConditionalScalar56

private theorem actual_cut
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (t : Nat) (ht : t<240) (n : Nat) (hw : n+1≤width)
    (p : List Nat) (hp : (rows.getD t []).take (n+1)=p)
    (a : Fin 2) (ha : a.val=highCarryAt (rows.getD t []) (scalarCarry t) (n+1)) :
    highCarryAt (rows.getD t []) (scalarCarry t) n=(p.getD n 0+a.val)/10 := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  have hi : n<(rows.getD t []).length := by rw [ports.1]; omega
  calc
    _ = ((rows.getD t []).getD n 0+
      highCarryAt (rows.getD t []) (scalarCarry t) (n+1))/10 :=
        highCarryAt_eq _ _ n hi
    _ = _ := by
      rw [take_value _ _ (n+1) n (Nat.lt_succ_self n) hp,←ha]

private theorem extend_one
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (t : Nat) (ht : t<240) (n : Nat) (hw : n+1≤width)
    (p : List Nat) (hp : (rows.getD t []).take n=p) :
    ∃ x : Fin 19, x.val=(rows.getD t []).getD n 0 ∧
      (rows.getD t []).take (n+1)=p ++ [x.val] := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  let x0 := (rows.getD t []).getD n 0
  have hn : n<(rows.getD t []).length := by rw [ports.1]; omega
  have qnext : (rows.getD t []).take (n+1)=p ++ [x0] := by
    rw [take_succ_getD _ n hn,hp]
  have xb : x0≤18 := ports.2.2.1 x0
    (List.mem_of_mem_take (by rw [qnext]; simp))
  exact ⟨⟨x0,Nat.lt_succ_of_le xb⟩,rfl,qnext⟩

structure IncomingProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (m z : Fin 19) (e a b : Fin 2) : Prop where
  previous56 : ∃ v : Fin 19, ∃ B : Fin 2,
    Terminal55SevenFifth.Source56Profile rows base v B
  earlier54 : ∃ j : Fin 3, ∃ x p y : Fin 19, ∃ A : Fin 2,
    Terminal57FiveIncoming54Conditional.Incoming54Profile rows base j x p y A
  width7 : 7≤width
  zval : z.val=(rows.getD (base+55) []).getD 5 0
  ecut : e.val=highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 5
  acut : a.val=highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 6
  bcut : b.val=highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 6
  q55 : (rows.getD (base+55) []).take 6=[7,6,7,m.val,12,z.val]
  q56 : (rows.getD (base+56) []).take 6=[14,12,15,9,5,U56 z.val a.val]
  q57 : (rows.getD (base+57) []).take 5=moving57 (U56 z.val a.val) b.val
  seed : (m.val=9 ∧ e.val=1) ∨ (m.val=14 ∧ e.val=0)
  source_link : (z.val+a.val)/10=e.val
  sixth_cases : U56 z.val a.val=4 ∨ U56 z.val a.val=13

/-- The original caller supplies width7 internally and retains the complete
accepted Source56 plus the full conditional Incoming54 witness. -/
theorem caps_phase57_five_fifteen_nine_incoming_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hfifteen : (rows.getD (base+57) []).getD 3 0=15)
    (hnine : (rows.getD (base+57) []).getD 4 0=9) :
    ∃ m z : Fin 19, ∃ e a b : Fin 2,
      IncomingProfile width rows base m z e a b := by
  have hw6 := Terminal55SevenFifth.caps_phase57_five_width_six
    width rows hc base hb hfive
  have hw5 : 5≤width := Nat.le_trans (by decide : 5≤6) hw6
  obtain ⟨v,B,prior⟩ := Terminal55SevenFifth.caps_phase57_five_source56_profile
    width rows hc base hb hfive
  have fourth57 : (rows.getD (base+57) []).getD 3 0=10+v.val :=
    take_value _ _ 4 3 (by decide) prior.fixed57
  have vFive : v.val=5 := by rw [hfifteen] at fourth57; omega
  have q56five : (rows.getD (base+56) []).take 5=[14,12,15,9,5] := by
    simpa only [vFive] using prior.q56
  obtain ⟨z0,m,w,A,D,old⟩ := prior.prior.prior.incoming
  obtain ⟨y,yval,q55five⟩ := extend_one width rows hc (base+55)
    (phase_lt base 55 hb (by decide)) 4 hw5 _ old.q55
  obtain ⟨e,ecut,out55five⟩ := actual_forward width rows hc base hb
    55 (by decide) 5 (by decide) hw5 5 (by decide)
  have q56image : (rows.getD (base+56) []).take 5=
      Terminal55SevenFifth.row56 m.val y e := by
    change (rows.getD (base+56) []).take 5=
      (step 55 ((rows.getD (base+55) []).take 5) e.val).take 5 at out55five
    simpa only [q55five,Terminal55SevenFifth.row56] using out55five
  have rec55four := actual_cut width rows hc (base+55)
    (phase_lt base 55 hb (by decide)) 4 hw5 _ q55five e ecut
  have first : (y.val+e.val)/10=1 := rec55four.symm.trans old.cut55_four
  have imageFive : (Terminal55SevenFifth.row56 m.val y e).getD 4 0=5 :=
    (take_value _ _ 5 4 (by decide) q56image).symm.trans
      (take_value _ _ 5 4 (by decide) q56five)
  have selected := incoming_twelve m.val y e old.xvalues first imageFive
  have q55fixed : (rows.getD (base+55) []).take 5=[7,6,7,m.val,12] := by
    simpa only [selected.1] using q55five
  obtain ⟨z,zval,q55⟩ := extend_one width rows hc (base+55)
    (phase_lt base 55 hb (by decide)) 5 hw6 _ q55fixed
  obtain ⟨a,acut,out55⟩ := actual_forward width rows hc base hb
    55 (by decide) 6 (by decide) hw6 6 (by decide)
  have q56model : (rows.getD (base+56) []).take 6=source56 m.val z a := by
    change (rows.getD (base+56) []).take 6=
      (step 55 ((rows.getD (base+55) []).take 6) a.val).take 6 at out55
    simpa only [q55,source56] using out55
  have rec55five := actual_cut width rows hc (base+55)
    (phase_lt base 55 hb (by decide)) 5 hw6 _ q55 a acut
  have source : (z.val+a.val)/10=e.val := rec55five.symm.trans ecut.symm
  have q56 : (rows.getD (base+56) []).take 6=[14,12,15,9,5,U56 z.val a.val] :=
    q56model.trans (source56_shape m.val e.val z a selected.2 source)
  obtain ⟨b,bcut,out56⟩ := actual_forward width rows hc base hb
    56 (by decide) 6 (by decide) hw6 5 (by decide)
  have q57 : (rows.getD (base+57) []).take 5=moving57 (U56 z.val a.val) b.val := by
    change (rows.getD (base+57) []).take 5=
      (step 56 ((rows.getD (base+56) []).take 6) b.val).take 5 at out56
    simpa only [q56,moving57] using out56
  have imageNine : (moving57 (U56 z.val a.val) b.val).getD 4 0=9 :=
    (take_value _ _ 5 4 (by decide) q57).symm.trans hnine
  have cases := incoming_sixth_cases (U56 z.val a.val) b.val
    (U56_bound z.val a.val) (Nat.le_of_lt_succ b.isLt) imageNine
  have hw7 : 7≤width := by
    by_cases h6 : width=6
    · have actualSix : (rows.getD (base+56) []).getD 5 0=U56 z.val a.val :=
        take_value _ _ 6 5 (by decide) q56
      have boundary := caps_scalar_tail width rows hc (base+56)
        (phase_lt base 56 hb (by decide))
      have last : (rows.getD (base+56) []).getD 5 0=scalar (base+56) := by
        simpa only [tailDigit,h6] using boundary
      have physical : U56 z.val a.val∈[14,2,8] := by
        rw [←actualSix,last]
        exact scalar56_values base hb
      exact False.elim (sixth_not_physical _ cases physical)
    · omega
  have earlier := Terminal57FiveIncoming54Conditional.caps_phase57_five_incoming54_profile
    width rows hc base hb hfive
  exact ⟨m,z,e,a,b,{
    previous56 := ⟨v,B,prior⟩
    earlier54 := earlier
    width7 := hw7
    zval := zval
    ecut := ecut
    acut := acut
    bcut := bcut
    q55 := q55
    q56 := q56
    q57 := q57
    seed := selected.2
    source_link := source
    sixth_cases := cases }⟩

private theorem incoming_nine_seventh_upper
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw7 : 7≤width)
    (j : Fin 3) (x p y : Fin 19) (a : Fin 2)
    (incoming : Terminal57FiveIncoming54Conditional.Incoming54Profile rows base j x p y a)
    (fixed55 : (rows.getD (base+55) []).take 6=[7,6,7,9,12,11]) :
    (rows.getD (base+55) []).getD 6 0≤12 := by
  have fourth := (take_value _ _ 6 3 (by decide) incoming.q55).symm.trans
    (take_value _ _ 6 3 (by decide) fixed55)
  have fifth := (take_value _ _ 6 4 (by decide) incoming.q55).symm.trans
    (take_value _ _ 6 4 (by decide) fixed55)
  have sixth := (take_value _ _ 6 5 (by decide) incoming.q55).symm.trans
    (take_value _ _ 6 5 (by decide) fixed55)
  have source := incoming_nine_twelve_eleven_source j x.val p.val y.val a.val
    (Nat.le_of_lt_succ x.isLt) (Nat.le_of_lt_succ p.isLt)
    (Nat.le_of_lt_succ y.isLt) (Nat.le_of_lt_succ a.isLt) fourth fifth sixth
  obtain ⟨t,tval,q54seven⟩ := extend_one width rows hc (base+54)
    (phase_lt base 54 hb (by decide)) 6 hw7 _ incoming.q54
  obtain ⟨b,bcut,out54⟩ := actual_forward width rows hc base hb
    54 (by decide) 7 (by decide) hw7 7 (by decide)
  have q55seven : (rows.getD (base+55) []).take 7=
      image55next j x.val p.val y.val t.val b.val := by
    change (rows.getD (base+55) []).take 7=
      (step 54 ((rows.getD (base+54) []).take 7) b.val).take 7 at out54
    simpa only [q54seven,image55next] using out54
  have rec54 := actual_cut width rows hc (base+54)
    (phase_lt base 54 hb (by decide)) 6 hw7 _ q54seven b bcut
  have last54 : (Terminal57FiveFourteenNineClosed.source54 j x.val p.val y.val ++
      [t.val]).getD 6 0=t.val := by
    have hj : j.val=0 ∨ j.val=1 ∨ j.val=2 := by omega
    rcases hj with hj | hj | hj
    · have he : j=(0 : Fin 3) := Fin.ext hj
      subst j
      rfl
    · have he : j=(1 : Fin 3) := Fin.ext hj
      subst j
      rfl
    · have he : j=(2 : Fin 3) := Fin.ext hj
      subst j
      rfl
  have link : (t.val+b.val)/10=a.val := by
    rw [last54] at rec54
    exact rec54.symm.trans incoming.acut.symm
  rw [take_value _ _ 7 6 (by decide) q55seven]
  exact image55next_upper j x.val p.val y.val a.val t.val b.val
    source (Nat.le_of_lt_succ a.isLt) link

private theorem narrow_sixth_upper
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw7 : 7≤width)
    (q55 : (rows.getD (base+55) []).take 6=[7,6,7,9,12,11])
    (cut55 : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 6=1)
    (upper55 : (rows.getD (base+55) []).getD 6 0≤12)
    (q56 : (rows.getD (base+56) []).take 6=[14,12,15,9,5,4]) :
    (rows.getD (base+57) []).getD 5 0≤10 := by
  obtain ⟨t,tval,q55seven⟩ := extend_one width rows hc (base+55)
    (phase_lt base 55 hb (by decide)) 6 hw7 _ q55
  obtain ⟨a,acut,out55⟩ := actual_forward width rows hc base hb
    55 (by decide) 7 (by decide) hw7 7 (by decide)
  have model56 : (rows.getD (base+56) []).take 7=narrow56 t.val a.val := by
    change (rows.getD (base+56) []).take 7=
      (step 55 ((rows.getD (base+55) []).take 7) a.val).take 7 at out55
    simpa only [q55seven,narrow56] using out55
  have rec55 := actual_cut width rows hc (base+55)
    (phase_lt base 55 hb (by decide)) 6 hw7 _ q55seven a acut
  have source : (t.val+a.val)/10=1 := rec55.symm.trans cut55
  have tb : t.val≤12 := by rw [tval]; exact upper55
  have upper56 : (rows.getD (base+56) []).getD 6 0≤6 := by
    rw [take_value _ _ 7 6 (by decide) model56]
    exact narrow56_upper t.val a.val tb (Nat.le_of_lt_succ a.isLt) source
  obtain ⟨r,rval,q56seven⟩ := extend_one width rows hc (base+56)
    (phase_lt base 56 hb (by decide)) 6 hw7 _ q56
  obtain ⟨d,dcut,out56⟩ := actual_forward width rows hc base hb
    56 (by decide) 7 (by decide) hw7 6 (by decide)
  have q57 : (rows.getD (base+57) []).take 6=reflected57 4 r.val d.val := by
    change (rows.getD (base+57) []).take 6=
      (step 56 ((rows.getD (base+56) []).take 7) d.val).take 6 at out56
    simpa only [q56seven,reflected57] using out56
  have rb : r.val≤6 := by rw [rval]; exact upper56
  rw [take_value _ _ 6 5 (by decide) q57]
  exact reflected57_four_upper r.val d.val rb (Nat.le_of_lt_succ d.isLt)

private theorem thirteen_sixth_upper
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw7 : 7≤width)
    (q56 : (rows.getD (base+56) []).take 6=[14,12,15,9,5,13]) :
    (rows.getD (base+57) []).getD 5 0≤13 := by
  obtain ⟨r,rval,q56seven⟩ := extend_one width rows hc (base+56)
    (phase_lt base 56 hb (by decide)) 6 hw7 _ q56
  obtain ⟨d,dcut,out56⟩ := actual_forward width rows hc base hb
    56 (by decide) 7 (by decide) hw7 6 (by decide)
  have q57 : (rows.getD (base+57) []).take 6=reflected57 13 r.val d.val := by
    change (rows.getD (base+57) []).take 6=
      (step 56 ((rows.getD (base+56) []).take 7) d.val).take 6 at out56
    simpa only [q56seven,reflected57] using out56
  rw [take_value _ _ 6 5 (by decide) q57]
  exact reflected57_thirteen_upper r.val d.val
    (Nat.le_of_lt_succ r.isLt) (Nat.le_of_lt_succ d.isLt)

theorem incoming_profile_sixth_upper
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (m z : Fin 19) (e a b : Fin 2)
    (p : IncomingProfile width rows base m z e a b) :
    (rows.getD (base+57) []).getD 5 0≤13 := by
  rcases p.sixth_cases with four | thirteen
  · have cases := source_four_cases m.val e.val z.val a.val p.seed
      (Nat.le_of_lt_succ z.isLt) (Nat.le_of_lt_succ a.isLt) p.source_link four
    obtain ⟨j,x,r,y,A,incoming⟩ := p.earlier54
    rcases cases with ⟨mNine,zEleven,aOne⟩ | ⟨mFourteen,zOne,aOne⟩
    · have q55 : (rows.getD (base+55) []).take 6=[7,6,7,9,12,11] := by
        simpa only [mNine,zEleven] using p.q55
      have q56 : (rows.getD (base+56) []).take 6=[14,12,15,9,5,4] := by
        simpa only [four] using p.q56
      have cut55 : highCarryAt (rows.getD (base+55) [])
          (scalarCarry (base+55)) 6=1 := p.acut.symm.trans aOne
      have bound55 := incoming_nine_seventh_upper width rows hc base hb p.width7
        j x r y A incoming q55
      have bound57 := narrow_sixth_upper width rows hc base hb p.width7
        q55 cut55 bound55 q56
      exact Nat.le_trans bound57 (by decide : 10≤13)
    · have q55 : (rows.getD (base+55) []).take 6=[7,6,7,14,12,1] := by
        simpa only [mFourteen,zOne] using p.q55
      have fourth := (take_value _ _ 6 3 (by decide) incoming.q55).symm.trans
        (take_value _ _ 6 3 (by decide) q55)
      have fifth := (take_value _ _ 6 4 (by decide) incoming.q55).symm.trans
        (take_value _ _ 6 4 (by decide) q55)
      have sixth := (take_value _ _ 6 5 (by decide) incoming.q55).symm.trans
        (take_value _ _ 6 5 (by decide) q55)
      have lower := incoming_fourteen_twelve_lower j x.val r.val y.val A.val
        (Nat.le_of_lt_succ x.isLt) (Nat.le_of_lt_succ r.isLt)
        (Nat.le_of_lt_succ y.isLt) (Nat.le_of_lt_succ A.isLt) fourth fifth
      have impossible : False := by omega
      exact impossible.elim
  · have q56 : (rows.getD (base+56) []).take 6=[14,12,15,9,5,13] := by
      simpa only [thirteen] using p.q56
    exact thirteen_sixth_upper width rows hc base hb p.width7 q56

theorem caps_phase57_five_fifteen_nine_sixth_upper
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hfifteen : (rows.getD (base+57) []).getD 3 0=15)
    (hnine : (rows.getD (base+57) []).getD 4 0=9) :
    (rows.getD (base+57) []).getD 5 0≤13 := by
  obtain ⟨m,z,e,a,b,p⟩ := caps_phase57_five_fifteen_nine_incoming_profile
    width rows hc base hb hfive hfifteen hnine
  exact incoming_profile_sixth_upper width rows hc base hb m z e a b p

private theorem future_nine_small_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+57) []).take 5=[8,9,5,15,9])
    (cut57 : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5=1)
    (cut59 : highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 5=1)
    (upper : (rows.getD (base+57) []).getD 5 0≤13) : False := by
  have hfive : (rows.getD (base+57) []).getD 2 0=5 :=
    take_value _ _ 5 2 (by decide) entry
  have hw6 := Terminal55SevenFifth.caps_phase57_five_width_six
    width rows hc base hb hfive
  obtain ⟨y,yval,q57⟩ := extend_one width rows hc (base+57)
    (phase_lt base 57 hb (by decide)) 5 hw6 _ entry
  obtain ⟨a,acut,out57⟩ := actual_forward width rows hc base hb
    57 (by decide) 6 (by decide) hw6 6 (by decide)
  have q58model : (rows.getD (base+58) []).take 6=out58 y.val a.val := by
    change (rows.getD (base+58) []).take 6=
      (step 57 ((rows.getD (base+57) []).take 6) a.val).take 6 at out57
    simpa only [q57,out58] using out57
  have rec57 := actual_cut width rows hc (base+57)
    (phase_lt base 57 hb (by decide)) 5 hw6 _ q57 a acut
  have source : (y.val+a.val)/10=1 := rec57.symm.trans cut57
  have yb : y.val≤13 := by rw [yval]; exact upper
  let u := (y.val+1)%10+(y.val+a.val)%10
  have ub : u≤8 := out58_upper y.val a.val yb (Nat.le_of_lt_succ a.isLt) source
  have q58 : (rows.getD (base+58) []).take 6=[16,18,11,11,0,u] :=
    q58model.trans (out58_shape y.val a.val source)
  obtain ⟨b,bcut,out58actual⟩ := actual_forward width rows hc base hb
    58 (by decide) 6 (by decide) hw6 6 (by decide)
  have q59 : (rows.getD (base+59) []).take 6=out59 u b.val := by
    change (rows.getD (base+59) []).take 6=
      (step 58 ((rows.getD (base+58) []).take 6) b.val).take 6 at out58actual
    simpa only [q58,out59] using out58actual
  have small59 : (rows.getD (base+59) []).getD 5 0≤8 := by
    rw [take_value _ _ 6 5 (by decide) q59]
    exact out59_upper u b.val ub (Nat.le_of_lt_succ b.isLt)
  have ports59 := edge_ports width (base+59) _ _
    (actual_edge width rows hc _ (phase_lt base 59 hb (by decide)))
  have i5 : 5<(rows.getD (base+59) []).length := by rw [ports59.1]; omega
  have bit59 := ports59.2.2.2.2.1 6
  have zero : ((rows.getD (base+59) []).getD 5 0+
      highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 6)/10=0 := by
    omega
  have link59 := highCarryAt_eq (rows.getD (base+59) []) (scalarCarry (base+59)) 5 i5
  exact Nat.zero_ne_one ((link59.trans zero).symm.trans cut59)

theorem caps_phase57_five_fifteen_nine_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hfifteen : (rows.getD (base+57) []).getD 3 0=15)
    (hnine : (rows.getD (base+57) []).getD 4 0=9) : False := by
  have cut4 := Terminal57FiveFifteenLowClosed.caps_phase57_five_fifteen_cut_one
    width rows hc base hb hfive hfifteen
  obtain ⟨w,x,a,b,c,d,p⟩ := Terminal57FiveNineReturn.caps_phase57_five_nine_return_profile
    width rows hc base hb hfive (Or.inr ⟨hfifteen,cut4⟩)
  have w15 : w.val=15 := p.wval.trans hfifteen
  have x9 : x.val=9 := p.xval.trans hnine
  have cuts := selected_nine w.val x.val a.val b.val c.val _ p.selection w15 x9
  have entry : (rows.getD (base+57) []).take 5=[8,9,5,15,9] := by
    simpa only [w15,x9] using p.q57
  have cut57 : highCarryAt (rows.getD (base+57) [])
      (scalarCarry (base+57)) 5=1 := p.acut.symm.trans cuts.1
  have cut59 : highCarryAt (rows.getD (base+59) [])
      (scalarCarry (base+59)) 5=1 := p.ccut.symm.trans cuts.2
  have upper := caps_phase57_five_fifteen_nine_sixth_upper
    width rows hc base hb hfive hfifteen hnine
  exact future_nine_small_excluded width rows hc base hb entry cut57 cut59 upper

theorem caps_phase57_five_fifteen_nine_prefix_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+57) []).take 5=[8,9,5,15,9]) : False :=
  caps_phase57_five_fifteen_nine_excluded width rows hc base hb
    (take_value _ _ 5 2 (by decide) entry)
    (take_value _ _ 5 3 (by decide) entry)
    (take_value _ _ 5 4 (by decide) entry)

theorem caps_phase57_five_fifteen_refined_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hfifteen : (rows.getD (base+57) []).getD 3 0=15) :
    ∃ w x : Fin 19, ∃ a b c d : Fin 2,
      Terminal57FiveNineReturn.ActualProfile rows base w x a b c d ∧
      (x.val,a.val)∈[(10,0),(14,0),(14,1)] := by
  have cut4 := Terminal57FiveFifteenLowClosed.caps_phase57_five_fifteen_cut_one
    width rows hc base hb hfive hfifteen
  obtain ⟨w,x,a,b,c,d,p⟩ := Terminal57FiveNineReturn.caps_phase57_five_nine_return_profile
    width rows hc base hb hfive (Or.inr ⟨hfifteen,cut4⟩)
  have w15 : w.val=15 := p.wval.trans hfifteen
  have notNine : x.val≠9 := by
    intro nine
    exact caps_phase57_five_fifteen_nine_excluded
      width rows hc base hb hfive hfifteen (p.xval.symm.trans nine)
  exact ⟨w,x,a,b,c,d,p,remaining_pairs w.val x.val a.val b.val c.val _
    p.selection w15 notNine⟩

theorem caps_phase57_five_fifteen_remaining_pairs
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hfifteen : (rows.getD (base+57) []).getD 3 0=15) :
    ((rows.getD (base+57) []).getD 4 0,
      highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5)∈
      [(10,0),(14,0),(14,1)] := by
  obtain ⟨w,x,a,b,c,d,p,selected⟩ := caps_phase57_five_fifteen_refined_profile
    width rows hc base hb hfive hfifteen
  simpa only [p.xval,p.acut] using selected

#print axioms caps_phase57_five_fifteen_nine_incoming_profile
#print axioms incoming_profile_sixth_upper
#print axioms caps_phase57_five_fifteen_nine_sixth_upper
#print axioms caps_phase57_five_fifteen_nine_excluded
#print axioms caps_phase57_five_fifteen_nine_prefix_excluded
#print axioms caps_phase57_five_fifteen_refined_profile
#print axioms caps_phase57_five_fifteen_remaining_pairs
end W20ScalarT240.Terminal57FiveFifteenNineConditionalClosed
