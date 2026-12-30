import P196.W20ScalarT240.Terminal57FiveElevenFutureAlgebra
import P196.W20ScalarT240.Terminal57FiveElevenIncomingActual
import P196.W20ScalarT240.Tail

namespace W20ScalarT240.Terminal57FiveElevenFuture
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private abbrev actual_edge := p196ElevenIncomingEdge
private abbrev take_succ_getD := p196ElevenIncomingExtend
private abbrev take_value := p196ElevenIncomingValue
private abbrev actual_forward := p196ElevenIncomingForward

private theorem width_from_sixth
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (sixth : (rows.getD (base+56) []).getD 5 0=3 ∨
      (rows.getD (base+56) []).getD 5 0=12) : 7≤width := by
  have hw6 := Terminal55SevenFifth.caps_phase57_five_width_six
    width rows hc base hb hfive
  by_cases equal : width=6
  · exfalso
    have tail := caps_scalar_tail width rows hc (base+56) (by omega)
    rw [equal] at tail
    change (rows.getD (base+56) []).getD 5 0=scalar (base+56) at tail
    have fixed : scalar (base+56)=14 ∨ scalar (base+56)=2 ∨
        scalar (base+56)=8 := by
      rcases hb with rfl | rfl | rfl <;> decide
    omega
  · omega

theorem caps_phase57_five_eleven_width_seven
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (heleven : (rows.getD (base+57) []).getD 3 0=11) : 7≤width := by
  obtain ⟨m,y,z,a,b,p⟩ :=
    Terminal57FiveElevenIncoming.caps_phase57_five_eleven_incoming_profile
      width rows hc base hb hfive heleven
  exact width_from_sixth width rows hc base hb hfive p.sixth56

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (x : Fin 14) (a b : Fin 2) : Prop where
  incoming : ∃ m y z : Fin 19, ∃ A B : Fin 2,
    Terminal57FiveElevenIncoming.ActualProfile rows base m y z A B
  width_seven : 7≤width
  source56 : ∃ u v : Fin 19, ∃ d : Fin 2,
    (rows.getD (base+56) []).take 7=[14,12,15,9,1,u.val,v.val] ∧
    (u.val=3 ∨ u.val=12) ∧
    d.val=highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 7 ∧
    (rows.getD (base+57) []).take 6=reflected56 u.val v.val d.val
  xval : x.val=(rows.getD (base+57) []).getD 5 0
  acut : a.val=highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6
  bcut : b.val=highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 6
  q57 : (rows.getD (base+57) []).take 6=[8,9,5,11,4,x.val]
  model58 : (rows.getD (base+58) []).take 6=row58 x.val a.val
  q58 : (rows.getD (base+58) []).take 6=[16,18,11,2,10,sixth58 x.val a.val]
  q59 : (rows.getD (base+59) []).take 6=row59 (sixth58 x.val a.val) b.val
  linked57 : (x.val+a.val)/10=1
  sixth57_bounds : 9≤x.val ∧ x.val≤13
  sixth58_cases : sixth58 x.val a.val≤7 ∨ sixth58 x.val a.val=9
  sixth59_upper : (rows.getD (base+59) []).getD 5 0≤8
  cut59_five_zero : highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 5=0
  q61 : (rows.getD (base+61) []).take 4=[7,8,12,15]
  cut61_four_one : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 4=1
  cut63_four_one : highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 4=1
  third65_sixteen : (rows.getD (base+65) []).getD 2 0=16

/-- A full original-caller continuation. The physical width-six boundary
is excluded before reading index six; depth7 at56 and depth6 at57/58 stay distinct. -/
theorem caps_phase57_five_eleven_future_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (heleven : (rows.getD (base+57) []).getD 3 0=11) :
    ∃ x : Fin 14, ∃ a b : Fin 2, ActualProfile width rows base x a b := by
  obtain ⟨m,y,z,A55,B56,old⟩ :=
    Terminal57FiveElevenIncoming.caps_phase57_five_eleven_incoming_profile
      width rows hc base hb hfive heleven
  have hw7 := width_from_sixth width rows hc base hb hfive old.sixth56
  obtain ⟨v56,B,seed⟩ := old.incoming56
  have fourth57 : (rows.getD (base+57) []).getD 3 0=10+v56.val :=
    take_value _ _ 4 3 (by decide) seed.fixed57
  have vOne : v56.val=1 := by omega
  have q56five : (rows.getD (base+56) []).take 5=[14,12,15,9,1] := by
    simpa only [vOne] using seed.q56
  have ports56 := edge_ports width (base+56) _ _
    (actual_edge width rows hc (base+56) (by omega))
  have ports57 := edge_ports width (base+57) _ _
    (actual_edge width rows hc (base+57) (by omega))
  have ports59 := edge_ports width (base+59) _ _
    (actual_edge width rows hc (base+59) (by omega))
  let u0 := (rows.getD (base+56) []).getD 5 0
  let v0 := (rows.getD (base+56) []).getD 6 0
  have q56six : (rows.getD (base+56) []).take 6=[14,12,15,9,1,u0] := by
    calc
      _ = (rows.getD (base+56) []).take 5 ++ [u0] :=
        take_succ_getD _ 5 (by rw [ports56.1]; omega)
      _ = [14,12,15,9,1,u0] := congrArg (fun q : List Nat => q++[u0]) q56five
  have q56seven : (rows.getD (base+56) []).take 7=[14,12,15,9,1,u0,v0] := by
    calc
      _ = (rows.getD (base+56) []).take 6 ++ [v0] :=
        take_succ_getD _ 6 (by rw [ports56.1]; omega)
      _ = [14,12,15,9,1,u0,v0] := congrArg (fun q : List Nat => q++[v0]) q56six
  have uCases : u0=3 ∨ u0=12 := old.sixth56
  have uBound : u0≤18 := by omega
  have vBound : v0≤18 := ports56.2.2.1 v0
    (List.mem_of_mem_take (by rw [q56seven]; simp))
  let u : Fin 19 := ⟨u0,Nat.lt_succ_of_le uBound⟩
  let v : Fin 19 := ⟨v0,Nat.lt_succ_of_le vBound⟩
  obtain ⟨d,dcut,out56⟩ := actual_forward width rows hc base hb
    56 (by decide) 7 (by decide) hw7 6 (by decide)
  have image56 : (rows.getD (base+57) []).take 6=reflected56 u.val v.val d.val := by
    change (rows.getD (base+57) []).take 6=
      (step 56 ((rows.getD (base+56) []).take 7) d.val).take 6 at out56
    simpa only [q56seven,reflected56,u,v] using out56
  let x0 := (rows.getD (base+57) []).getD 5 0
  have upper : x0≤13 := by
    change (rows.getD (base+57) []).getD 5 0≤13
    rw [take_value _ _ 6 5 (by decide) image56]
    exact reflected56_upper u.val v.val d.val uCases vBound (Nat.le_of_lt_succ d.isLt)
  let x : Fin 14 := ⟨x0,Nat.lt_succ_of_le upper⟩
  have q57 : (rows.getD (base+57) []).take 6=[8,9,5,11,4,x.val] := by
    calc
      _ = (rows.getD (base+57) []).take 5 ++ [x.val] :=
        take_succ_getD _ 5 (by rw [ports57.1]; omega)
      _ = [8,9,5,11,4,x.val] := congrArg (fun q : List Nat => q++[x.val]) old.q57
  obtain ⟨a,acut,out57⟩ := actual_forward width rows hc base hb
    57 (by decide) 6 (by decide) (by omega) 6 (by decide)
  have image58 : (rows.getD (base+58) []).take 6=row58 x.val a.val := by
    change (rows.getD (base+58) []).take 6=
      (step 57 ((rows.getD (base+57) []).take 6) a.val).take 6 at out57
    simpa only [q57,row58] using out57
  have link57 := highCarryAt_eq (rows.getD (base+57) []) (scalarCarry (base+57)) 5
    (by rw [ports57.1]; omega)
  have linked57 : (x.val+a.val)/10=1 := by
    change highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5=
      (x.val+highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6)/10 at link57
    rw [←acut,old.cut57_five] at link57
    exact link57.symm
  have q58 : (rows.getD (base+58) []).take 6=[16,18,11,2,10,sixth58 x.val a.val] :=
    image58.trans (row58_shape x.val a.val linked57)
  obtain ⟨b,bcut,out58⟩ := actual_forward width rows hc base hb
    58 (by decide) 6 (by decide) (by omega) 6 (by decide)
  have q59 : (rows.getD (base+59) []).take 6=row59 (sixth58 x.val a.val) b.val := by
    change (rows.getD (base+59) []).take 6=
      (step 58 ((rows.getD (base+58) []).take 6) b.val).take 6 at out58
    simpa only [q58,row59] using out58
  have xUpper : x.val≤13 := Nat.le_of_lt_succ x.isLt
  have aBound : a.val≤1 := Nat.le_of_lt_succ a.isLt
  have bBound : b.val≤1 := Nat.le_of_lt_succ b.isLt
  have upper59 : (rows.getD (base+59) []).getD 5 0≤8 := by
    rw [take_value _ _ 6 5 (by decide) q59]
    exact row59_upper x.val a.val b.val xUpper aBound bBound linked57
  have link59 := highCarryAt_eq (rows.getD (base+59) []) (scalarCarry (base+59)) 5
    (by rw [ports59.1]; omega)
  change highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 5=
    ((rows.getD (base+59) []).getD 5 0+
      highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 6)/10 at link59
  have high59bound := ports59.2.2.2.2.1 6
  have cut59 : highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 5=0 := by
    omega
  obtain ⟨w,X,A57,B58,C59,D60,nine⟩ := old.later
  have wEleven : w.val=11 := nine.wval.trans heleven
  have cZero : C59.val=0 := nine.ccut.trans cut59
  have fourth61 : (rows.getD (base+61) []).getD 3 0=15 :=
    return_fifteen _ _ _ _ _ _ nine.selection wEleven cZero
  obtain ⟨r,A61,B62,C63,D64,later⟩ := nine.later
  have rFifteen : r.val=15 := later.wval.trans fourth61
  have future := fifteen_ports _ _ _ _ _ later.selection rFifteen
  have q61 : (rows.getD (base+61) []).take 4=[7,8,12,15] := by
    simpa only [rFifteen] using later.q61
  have third65 : (rows.getD (base+65) []).getD 2 0=16 := future.2.2
  exact ⟨x,a,b,{
    incoming := ⟨m,y,z,A55,B56,old⟩
    width_seven := hw7
    source56 := ⟨u,v,d,q56seven,uCases,dcut,image56⟩
    xval := rfl
    acut := acut
    bcut := bcut
    q57 := q57
    model58 := image58
    q58 := q58
    q59 := q59
    linked57 := linked57
    sixth57_bounds := ⟨by omega,xUpper⟩
    sixth58_cases := sixth58_cases x.val a.val xUpper aBound linked57
    sixth59_upper := upper59
    cut59_five_zero := cut59
    q61 := q61
    cut61_four_one := later.acut.symm.trans future.1
    cut63_four_one := later.ccut.symm.trans future.2.1
    third65_sixteen := third65 }⟩

theorem caps_phase57_five_eleven_later_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (heleven : (rows.getD (base+57) []).getD 3 0=11) :
    (rows.getD (base+61) []).take 4=[7,8,12,15] ∧
    highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 5=0 ∧
    highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 4=1 ∧
    highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 4=1 ∧
    (rows.getD (base+65) []).getD 2 0=16 := by
  obtain ⟨x,a,b,p⟩ := caps_phase57_five_eleven_future_profile
    width rows hc base hb hfive heleven
  exact ⟨p.q61,p.cut59_five_zero,p.cut61_four_one,p.cut63_four_one,p.third65_sixteen⟩

#print axioms caps_phase57_five_eleven_width_seven
#print axioms caps_phase57_five_eleven_future_profile
#print axioms caps_phase57_five_eleven_later_ports
end W20ScalarT240.Terminal57FiveElevenFuture
