import P196.W20ScalarT240.Terminal13SevenNineSeventhAlgebra
import P196.W20ScalarT240.Terminal17SixEightElevenClosed

namespace W20ScalarT240.Terminal13SevenNineSeventh
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤17) : base+t<240 := by omega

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

structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (x : Fin 19) (a b c d e : Fin 2) : Prop where
  prior13 : ∃ D : Fin 2,
    D.val=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 6 ∧
    (rows.getD (base+13) []).take 6=[8,6,6,8,7,9] ∧
    (rows.getD (base+14) []).take 6=[17,12,12,16,15,9] ∧
    (rows.getD (base+15) []).take 6=[8,11,6,10,13,6] ∧
    (rows.getD (base+16) []).take 6=[17,2,14,1,7,13] ∧
    (rows.getD (base+17) []).take 5=[10,7,6,8,11]
  prior17 : ∃ A B C D : Fin 2,
    Terminal17SixEightElevenFuture.ActualProfile rows base A B C D ∧ A.val=1
  xval : x.val=(rows.getD (base+13) []).getD 6 0
  acut : a.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 7
  bcut : b.val=highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 7
  ccut : c.val=highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 7
  dcut : d.val=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 7
  ecut : e.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6
  cut13six : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1
  cut14six : highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 6=1
  cut15six : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0
  cut17four : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 4=1
  cut17five : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 5=1
  q13 : (rows.getD (base+13) []).take 7=[8,6,6,8,7,9,x.val]
  q14 : (rows.getD (base+14) []).take 7=row14 x a
  q15 : (rows.getD (base+15) []).take 7=row15 x a b
  q16 : (rows.getD (base+16) []).take 7=row16 x a b c
  q17 : (rows.getD (base+17) []).take 6=row17 x a b c d
  gate13 : (x.val+a.val)/10=1
  gate14 : ((row14 x a).getD 6 0+b.val)/10=1
  gate15 : ((row15 x a b).getD 6 0+c.val)/10=0
  gate17 : ((row17 x a b c d).getD 5 0+e.val)/10=1
  selected : Selected x.val a.val c.val e.val ((rows.getD (base+17) []).getD 5 0)

/-- The new seventh coefficient uses the SAME original rows and all five
new suffix bits. Width7 is an explicit premise. -/
theorem caps_low11_phase13_seven_nine_seventh_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=9) :
    ∃ x : Fin 19, ∃ a b c d e : Fin 2, ActualProfile rows base x a b c d e := by
  obtain ⟨oldD,oldDcut,cut13six,cut14six,cut15six,cut17four,
      q13six,q14six,q15six,q16six,q17five⟩ :=
    Terminal13LowSevenNine.caps_low11_phase13_seven_nine_future
      width rows hc base hb k11 hentry hfifth hsixth
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤7) hw
  obtain ⟨A,B,C,D,prior17,oldAone⟩ :=
    Terminal17SixEightElevenFuture.caps_phase17_six_eight_eleven_high_profile
      width rows hc base hb hw6 q17five
  have cut17five : highCarryAt (rows.getD (base+17) [])
      (scalarCarry (base+17)) 5=1 := prior17.acut.symm.trans oldAone
  have ports13 := edge_ports width (base+13) _ _
    (actual_edge width rows hc (base+13) (phase_lt base 13 hb (by decide)))
  have lt6 : 6<width := Nat.lt_of_lt_of_le (by decide : 6<7) hw
  let x0 := (rows.getD (base+13) []).getD 6 0
  have q13seven : (rows.getD (base+13) []).take 7=[8,6,6,8,7,9,x0] := by
    calc
      _ = (rows.getD (base+13) []).take 6 ++ [x0] :=
        take_succ_getD _ 6 (by rw [ports13.1]; exact lt6)
      _ = [8,6,6,8,7,9,x0] :=
        congrArg (fun s : List Nat => s ++ [x0]) q13six
  have xb : x0≤18 := ports13.2.2.1 x0
    (List.mem_of_mem_take (by rw [q13seven]; simp))
  let x : Fin 19 := ⟨x0,Nat.lt_succ_of_le xb⟩
  have xval : x.val=(rows.getD (base+13) []).getD 6 0 := rfl
  have q13 : (rows.getD (base+13) []).take 7=[8,6,6,8,7,9,x.val] := q13seven
  obtain ⟨a,aa,f13⟩ := caps_forward_prefix width rows hc base hb
    13 (by decide) 7 (by decide) hw 7 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 7 := aa
  have q14 : (rows.getD (base+14) []).take 7=row14 x a := by
    change (rows.getD (base+14) []).take 7=
      (step 13 ((rows.getD (base+13) []).take 7) a.val).take 7 at f13
    simpa only [q13,row14] using f13
  obtain ⟨b,ba,f14⟩ := caps_forward_prefix width rows hc base hb
    14 (by decide) 7 (by decide) hw 7 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 7 := ba
  have q15 : (rows.getD (base+15) []).take 7=row15 x a b := by
    change (rows.getD (base+15) []).take 7=
      (step 14 ((rows.getD (base+14) []).take 7) b.val).take 7 at f14
    simpa only [q14,row15] using f14
  obtain ⟨c,ca,f15⟩ := caps_forward_prefix width rows hc base hb
    15 (by decide) 7 (by decide) hw 7 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 7 := ca
  have q16 : (rows.getD (base+16) []).take 7=row16 x a b c := by
    change (rows.getD (base+16) []).take 7=
      (step 15 ((rows.getD (base+15) []).take 7) c.val).take 7 at f15
    simpa only [q15,row16] using f15
  obtain ⟨d,da,f16⟩ := caps_forward_prefix width rows hc base hb
    16 (by decide) 7 (by decide) hw 6 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 7 := da
  have q17 : (rows.getD (base+17) []).take 6=row17 x a b c d := by
    change (rows.getD (base+17) []).take 6=
      (step 16 ((rows.getD (base+16) []).take 7) d.val).take 6 at f16
    simpa only [q16,row17] using f16
  have rec13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=
      ((rows.getD (base+13) []).getD 6 0+
        highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 7)/10 :=
    highCarryAt_eq _ _ 6 (by rw [ports13.1]; exact lt6)
  rw [←xval,←acut] at rec13
  have gate13 : (x.val+a.val)/10=1 := rec13.symm.trans cut13six
  have ports14 := edge_ports width (base+14) _ _
    (actual_edge width rows hc (base+14) (phase_lt base 14 hb (by decide)))
  have value14 : (rows.getD (base+14) []).getD 6 0=(row14 x a).getD 6 0 :=
    take_value _ _ 7 6 (by decide) q14
  have rec14 : highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 6=
      ((rows.getD (base+14) []).getD 6 0+
        highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 7)/10 :=
    highCarryAt_eq _ _ 6 (by rw [ports14.1]; exact lt6)
  rw [value14,←bcut] at rec14
  have gate14 : ((row14 x a).getD 6 0+b.val)/10=1 := rec14.symm.trans cut14six
  have ports15 := edge_ports width (base+15) _ _
    (actual_edge width rows hc (base+15) (phase_lt base 15 hb (by decide)))
  have value15 : (rows.getD (base+15) []).getD 6 0=(row15 x a b).getD 6 0 :=
    take_value _ _ 7 6 (by decide) q15
  have rec15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=
      ((rows.getD (base+15) []).getD 6 0+
        highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 7)/10 :=
    highCarryAt_eq _ _ 6 (by rw [ports15.1]; exact lt6)
  rw [value15,←ccut] at rec15
  have gate15 : ((row15 x a b).getD 6 0+c.val)/10=0 := rec15.symm.trans cut15six
  have ports17 := edge_ports width (base+17) _ _
    (actual_edge width rows hc (base+17) (phase_lt base 17 hb (by decide)))
  let e : Fin 2 := ⟨highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6,
    Nat.lt_succ_of_le (ports17.2.2.2.2.1 6)⟩
  have ecut : e.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6 := rfl
  have value17 : (rows.getD (base+17) []).getD 5 0=(row17 x a b c d).getD 5 0 :=
    take_value _ _ 6 5 (by decide) q17
  have rec17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 5=
      ((rows.getD (base+17) []).getD 5 0+
        highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6)/10 :=
    highCarryAt_eq _ _ 5
      (by rw [ports17.1]; exact Nat.lt_of_lt_of_le (by decide : 5<7) hw)
  rw [value17,←ecut] at rec17
  have gate17 : ((row17 x a b c d).getD 5 0+e.val)/10=1 := rec17.symm.trans cut17five
  have selected : Selected x.val a.val c.val e.val
      ((rows.getD (base+17) []).getD 5 0) := by
    rw [value17]
    exact certificate x a b c d e gate13 gate14 gate15 gate17
  refine ⟨x,a,b,c,d,e,?_⟩
  exact {
    prior13 := ⟨oldD,oldDcut,q13six,q14six,q15six,q16six,q17five⟩
    prior17 := ⟨A,B,C,D,prior17,oldAone⟩
    xval := xval
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    ecut := ecut
    cut13six := cut13six
    cut14six := cut14six
    cut15six := cut15six
    cut17four := cut17four
    cut17five := cut17five
    q13 := q13
    q14 := q14
    q15 := q15
    q16 := q16
    q17 := q17
    gate13 := gate13
    gate14 := gate14
    gate15 := gate15
    gate17 := gate17
    selected := selected }

theorem caps_low11_phase13_seven_nine_seventh_cover
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=9) :
    ((rows.getD (base+13) []).getD 6 0=15 ∨
      (rows.getD (base+13) []).getD 6 0=16 ∨
      (rows.getD (base+13) []).getD 6 0=18) ∧
    ((rows.getD (base+17) []).getD 5 0=9 ∨
      (rows.getD (base+17) []).getD 5 0=10 ∨
      (rows.getD (base+17) []).getD 5 0=11 ∨
      (rows.getD (base+17) []).getD 5 0=12) := by
  obtain ⟨x,a,b,c,d,e,p⟩ := caps_low11_phase13_seven_nine_seventh_profile
    width rows hc base hb hw k11 hentry hfifth hsixth
  simpa only [p.xval] using
    selected_values x.val a.val c.val e.val _ p.selected

theorem caps_low11_phase13_seven_nine_fifteen_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=9)
    (hseventh : (rows.getD (base+13) []).getD 6 0=15) :
    highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 7=1 ∧
    highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 7=1 ∧
    highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6=1 ∧
    (rows.getD (base+17) []).getD 5 0=9 := by
  obtain ⟨x,a,b,c,d,e,p⟩ := caps_low11_phase13_seven_nine_seventh_profile
    width rows hc base hb hw k11 hentry hfifth hsixth
  have sel : Selected 15 a.val c.val e.val ((rows.getD (base+17) []).getD 5 0) := by
    simpa only [p.xval,hseventh] using p.selected
  have out := selected_fifteen _ _ _ _ sel
  exact ⟨p.acut.symm.trans out.1,p.ccut.symm.trans out.2.1,
    p.ecut.symm.trans out.2.2.1,out.2.2.2⟩

#print axioms caps_low11_phase13_seven_nine_seventh_profile
#print axioms caps_low11_phase13_seven_nine_seventh_cover
#print axioms caps_low11_phase13_seven_nine_fifteen_ports
end W20ScalarT240.Terminal13SevenNineSeventh
