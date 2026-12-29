import P196.W20ScalarT240.Terminal33SevenTwelveEightFiveFutureAlgebra
import P196.W20ScalarT240.Terminal13SevenTenThirteenFiveZeroReturnActual
import P196.W20ScalarT240.Terminal41TripleFutureActual

namespace W20ScalarT240.Terminal33SevenTwelveEightFiveFuture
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

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [take_getD q n i hi] using value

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

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (z : Fin 19) (A B C D E : Fin 2) (t : Fin 10) (a b c d : Fin 2) : Prop where
  prior : Terminal33SevenTwelveEightSmallFifth.ActualProfile width rows base z A B C D E
  future41 : ∃ u w : Fin 2, ∃ x : Fin 19, ∃ a41 b41 c41 d41 h : Fin 2,
    Terminal41TripleFuture.ActualProfile rows base u w x a41 b41 c41 d41 h
  tval : t.val=(rows.getD (base+37) []).getD 3 0
  acut : a.val=highCarryAt (rows.getD (base+37) []) (scalarCarry (base+37)) 4
  bcut : b.val=highCarryAt (rows.getD (base+38) []) (scalarCarry (base+38)) 4
  ccut : c.val=highCarryAt (rows.getD (base+39) []) (scalarCarry (base+39)) 4
  dcut : d.val=highCarryAt (rows.getD (base+40) []) (scalarCarry (base+40)) 4
  same_cut37 : a.val=E.val
  q37 : (rows.getD (base+37) []).take 4=[12,11,9,t.val]
  q38 : (rows.getD (base+38) []).take 4=row38 t.val a.val
  q39 : (rows.getD (base+39) []).take 4=row39 t.val a.val b.val
  q40 : (rows.getD (base+40) []).take 4=row40 t.val a.val b.val c.val
  q41 : (rows.getD (base+41) []).take 3=row41 t.val a.val b.val c.val d.val
  pair41 : (rows.getD (base+41) []).take 2=[2,7]
  cut38three : highCarryAt (rows.getD (base+38) []) (scalarCarry (base+38)) 3=1
  cut39three : highCarryAt (rows.getD (base+39) []) (scalarCarry (base+39)) 3=0
  cut41two : highCarryAt (rows.getD (base+41) []) (scalarCarry (base+41)) 2=1
  cut43two : highCarryAt (rows.getD (base+43) []) (scalarCarry (base+43)) 2=0
  cut43three : highCarryAt (rows.getD (base+43) []) (scalarCarry (base+43)) 3=0
  gate37 : (t.val+a.val)/10=0
  gate38 : ((row38 t.val a.val).getD 3 0+b.val)/10=1
  gate39 : ((row39 t.val a.val b.val).getD 3 0+c.val)/10=0
  selected : Selection t.val a.val c.val ((rows.getD (base+41) []).getD 2 0)
  source_opposite : A.val+C.val=1
  late_rows :
    (highCarryAt (rows.getD (base+47) []) (scalarCarry (base+47)) 2=0 ∧
      (rows.getD (base+43) []).take 3=[11,10,6] ∧
      (rows.getD (base+44) []).take 3=[3,1,13] ∧
      (rows.getD (base+45) []).take 2=[4,5]) ∨
    (highCarryAt (rows.getD (base+47) []) (scalarCarry (base+47)) 2=1 ∧
      (rows.getD (base+43) []).take 3=[11,10,7] ∧
      (rows.getD (base+44) []).take 3=[3,1,15] ∧
      (rows.getD (base+45) []).take 2=[4,7])

theorem caps_phase33_seven_twelve_eight_five_future_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (z : Fin 19) (small_z : z.val=2 ∨ z.val=3 ∨ z.val=4)
    (entry : (rows.getD (base+33) []).take 5=[10,7,12,8,z.val]) :
    ∃ A B C D E : Fin 2, ∃ t : Fin 10, ∃ a b c d : Fin 2,
      ActualProfile width rows base z A B C D E t a b c d := by
  obtain ⟨A,B,C,D,E,prior⟩:=
    Terminal33SevenTwelveEightSmallFifth.caps_phase33_seven_twelve_eight_small_fifth_profile
      width rows hc base hb z small_z entry
  have hw : 4≤width := Nat.le_trans (by decide) prior.width_five
  obtain ⟨oldFourth,old33A,old33B,old33C,old33D,old33⟩:=prior.prior
  obtain ⟨oldU,oldX,oldA,oldB,oldC,oldD,oldV,oldW,p37⟩:=old33.future37
  have oldUzero : oldU.val=0 := p37.ucut.trans old33.cut37_two
  have oldXnine : oldX.val=9 := p37.xval.trans prior.selected.2.1
  have notBoth : ¬(oldV.val=1 ∧ oldW.val=1) := by
    intro h
    exact Terminal37TripleFuture.caps_phase41_cuts_not_both_one width rows hc base hb
      ⟨p37.vcut.symm.trans h.1,p37.wcut.symm.trans h.2⟩
  have ports:=old_nine_ports oldU.val oldX.val oldA.val oldB.val oldC.val oldV.val oldW.val
    _ _ _ _ p37.reduced oldUzero oldXnine (Nat.le_of_lt_succ oldC.isLt) notBoth
  rcases ports with ⟨oldVone,oldWzero,oldAzero,oldBone,oldCzero,old38,old39,old40,old41⟩
  have cut38three : highCarryAt (rows.getD (base+38) []) (scalarCarry (base+38)) 3=1 :=
    p37.bcut.symm.trans oldBone
  have cut39three : highCarryAt (rows.getD (base+39) []) (scalarCarry (base+39)) 3=0 :=
    p37.ccut.symm.trans oldCzero
  have cut41two : highCarryAt (rows.getD (base+41) []) (scalarCarry (base+41)) 2=1 :=
    p37.vcut.symm.trans oldVone
  have cut43two : highCarryAt (rows.getD (base+43) []) (scalarCarry (base+43)) 2=0 :=
    p37.wcut.symm.trans oldWzero
  have values:=Terminal33SevenTwelveEightSmallFifth.selection_values z.val A.val C.val E.val
    ((rows.getD (base+37) []).getD 2 0) ((rows.getD (base+37) []).getD 3 0)
    (Nat.le_of_lt_succ C.isLt) prior.selected
  have tbound : (rows.getD (base+37) []).getD 3 0<10 := by
    have h:=values.2.2
    omega
  let t : Fin 10 := ⟨(rows.getD (base+37) []).getD 3 0,tbound⟩
  have tval : t.val=(rows.getD (base+37) []).getD 3 0 := rfl
  have small : t.val=7 ∨ t.val=8 ∨ t.val=9 := by
    change (rows.getD (base+37) []).getD 3 0=7 ∨
      (rows.getD (base+37) []).getD 3 0=8 ∨
      (rows.getD (base+37) []).getD 3 0=9
    exact values.2.2
  have p37edge:=edge_ports width (base+37) _ _
    (actual_edge width rows hc (base+37) (phase_lt base 37 hb (by decide)))
  have short37 : (rows.getD (base+37) []).take 3=[12,11,9] := by
    simpa only [oldUzero,oldXnine] using p37.q37
  have q37 : (rows.getD (base+37) []).take 4=[12,11,9,t.val] := by
    calc
      _ = (rows.getD (base+37) []).take 3 ++ [(rows.getD (base+37) []).getD 3 0] :=
        take_succ_getD _ 3 (by rw [p37edge.1]; omega)
      _ = [12,11,9] ++ [t.val] := by rw [short37,←tval]
      _ = _ := rfl
  obtain ⟨a,ad,e37⟩:=caps_forward_prefix width rows hc base hb
    37 (by decide) 4 (by decide) hw 4 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+37) []) (scalarCarry (base+37)) 4 := ad
  have q38 : (rows.getD (base+38) []).take 4=row38 t.val a.val := by
    change (rows.getD (base+38) []).take 4=
      (step 37 ((rows.getD (base+37) []).take 4) a.val).take 4 at e37
    simpa only [q37,row38] using e37
  obtain ⟨b,bd,e38⟩:=caps_forward_prefix width rows hc base hb
    38 (by decide) 4 (by decide) hw 4 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+38) []) (scalarCarry (base+38)) 4 := bd
  have q39 : (rows.getD (base+39) []).take 4=row39 t.val a.val b.val := by
    change (rows.getD (base+39) []).take 4=
      (step 38 ((rows.getD (base+38) []).take 4) b.val).take 4 at e38
    simpa only [q38,row39] using e38
  obtain ⟨c,cd,e39⟩:=caps_forward_prefix width rows hc base hb
    39 (by decide) 4 (by decide) hw 4 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+39) []) (scalarCarry (base+39)) 4 := cd
  have q40 : (rows.getD (base+40) []).take 4=row40 t.val a.val b.val c.val := by
    change (rows.getD (base+40) []).take 4=
      (step 39 ((rows.getD (base+39) []).take 4) c.val).take 4 at e39
    simpa only [q39,row40] using e39
  obtain ⟨d,dd,e40⟩:=caps_forward_prefix width rows hc base hb
    40 (by decide) 4 (by decide) hw 3 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+40) []) (scalarCarry (base+40)) 4 := dd
  have q41 : (rows.getD (base+41) []).take 3=row41 t.val a.val b.val c.val d.val := by
    change (rows.getD (base+41) []).take 3=
      (step 40 ((rows.getD (base+40) []).take 4) d.val).take 3 at e40
    simpa only [q40,row41] using e40
  have rec37:=highCarryAt_eq (rows.getD (base+37) []) (scalarCarry (base+37)) 3
    (by rw [p37edge.1]; omega)
  have gate37 : (t.val+a.val)/10=0 := by
    rw [prior.cut37three,←tval,←acut] at rec37
    exact rec37.symm
  have p38edge:=edge_ports width (base+38) _ _
    (actual_edge width rows hc (base+38) (phase_lt base 38 hb (by decide)))
  have rec38:=highCarryAt_eq (rows.getD (base+38) []) (scalarCarry (base+38)) 3
    (by rw [p38edge.1]; omega)
  have gate38 : ((row38 t.val a.val).getD 3 0+b.val)/10=1 := by
    rw [cut38three,take_value _ _ 4 3 (by decide) q38,←bcut] at rec38
    exact rec38.symm
  have p39edge:=edge_ports width (base+39) _ _
    (actual_edge width rows hc (base+39) (phase_lt base 39 hb (by decide)))
  have rec39:=highCarryAt_eq (rows.getD (base+39) []) (scalarCarry (base+39)) 3
    (by rw [p39edge.1]; omega)
  have gate39 : ((row39 t.val a.val b.val).getD 3 0+c.val)/10=0 := by
    rw [cut39three,take_value _ _ 4 3 (by decide) q39,←ccut] at rec39
    exact rec39.symm
  obtain ⟨u41,w43,x41,a41,b41,c41,d41,h47,p41⟩:=
    Terminal41TripleFuture.caps_phase41_triple_profile width rows hc base hb
  have uone : u41.val=1 := p41.ucut.trans cut41two
  have wzero : w43.val=0 := p41.wcut.trans cut43two
  have cover41 : Terminal41TripleFuture.ThirdCover 1 0
      ((rows.getD (base+41) []).getD 2 0) := by
    simpa only [uone,wzero,p41.xval] using p41.reduced.1
  have lateCover:=cover_one_zero _ cover41
  have computedCover : LateThird ((row41 t.val a.val b.val c.val d.val).getD 2 0) := by
    rw [take_value _ _ 3 2 (by decide) q41] at lateCover
    exact lateCover
  have selected : Selection t.val a.val c.val ((rows.getD (base+41) []).getD 2 0) := by
    rw [take_value _ _ 3 2 (by decide) q41]
    exact certificate t a b c d small gate37 gate38 gate39 computedCover
  have opposite : A.val+C.val=1 :=
    source_opposite _ _ _ _ _ _ _ _ _ _ prior.selected tval selected
  have latePorts:=late_zero_ports u41.val w43.val x41.val a41.val b41.val c41.val h47.val
    _ _ _ _ p41.reduced wzero
  have cut43three : highCarryAt (rows.getD (base+43) []) (scalarCarry (base+43)) 3=0 :=
    p41.ccut.symm.trans latePorts.1
  refine ⟨A,B,C,D,E,t,a,b,c,d,{
    prior:=prior
    future41:=⟨u41,w43,x41,a41,b41,c41,d41,h47,p41⟩
    tval:=tval,acut:=acut,bcut:=bcut,ccut:=ccut,dcut:=dcut
    same_cut37:=acut.trans prior.ecut.symm,q37:=q37,q38:=q38,q39:=q39,q40:=q40,q41:=q41
    pair41:=old41,cut38three:=cut38three,cut39three:=cut39three
    cut41two:=cut41two,cut43two:=cut43two,cut43three:=cut43three
    gate37:=gate37,gate38:=gate38,gate39:=gate39,selected:=selected
    source_opposite:=opposite,late_rows:=?_ }⟩
  simpa only [p41.hcut] using latePorts.2

structure ExceptionalProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Terminal13SevenTenThirteenFiveZeroReturn.ExceptionalReturnProfile width rows base
  future : ∃ A B C D E : Fin 2, ∃ t : Fin 10, ∃ a b c d : Fin 2,
    ActualProfile width rows base (3 : Fin 19) A B C D E t a b c d
  source_opposite : highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 5+
    highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 5=1
  fourth37 : (rows.getD (base+37) []).getD 3 0=7 ∨ (rows.getD (base+37) []).getD 3 0=8
  pair41 : (rows.getD (base+41) []).take 2=[2,7]
  third41 : LateThird ((rows.getD (base+41) []).getD 2 0)
  cut41two : highCarryAt (rows.getD (base+41) []) (scalarCarry (base+41)) 2=1
  cut43two : highCarryAt (rows.getD (base+43) []) (scalarCarry (base+43)) 2=0
  cut43three : highCarryAt (rows.getD (base+43) []) (scalarCarry (base+43)) 3=0
  pair45 : (rows.getD (base+45) []).take 2=[4,5] ∨ (rows.getD (base+45) []).take 2=[4,7]

structure OriginalProfile (width : Nat) (rows : List (List Nat)) (base : Nat) (k11 : Fin 2) : Prop where
  prior : Terminal13SevenTenThirteenFiveZeroReturn.OriginalProfile width rows base k11
  exceptional : (rows.getD (base+25) []).getD 4 0=9 →
    highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 5=1 →
    ((rows.getD (base+17) []).getD 9 0=4 ∨ (rows.getD (base+17) []).getD 9 0=9) →
    ExceptionalProfile width rows base

theorem caps_low11_phase13_five_zero_forty_one_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0)
    (sixth17 : (rows.getD (base+17) []).getD 5 0=13) :
    OriginalProfile width rows base k11 := by
  have prior:=Terminal13SevenTenThirteenFiveZeroReturn.caps_low11_phase13_seven_ten_thirteen_five_zero_return_profile
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17
  refine { prior:=prior,exceptional:=?_ }
  intro fifth25 cut25 large
  have old:=prior.exceptional fifth25 cut25 large
  obtain ⟨A,B,C,D,E,t,a,b,c,d,future⟩:=caps_phase33_seven_twelve_eight_five_future_profile
    width rows hc base hb (3 : Fin 19) (Or.inr (Or.inl rfl)) old.q33
  have source_sum : highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 5+
      highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 5=1 := by
    simpa only [future.prior.acut,future.prior.ccut] using future.source_opposite
  have values:=selection_values t.val a.val c.val ((rows.getD (base+41) []).getD 2 0)
    (Nat.le_of_lt_succ c.isLt) future.selected
  have fourth37 : (rows.getD (base+37) []).getD 3 0=7 ∨
      (rows.getD (base+37) []).getD 3 0=8 := by
    simpa only [future.tval] using values.1
  have pair45 : (rows.getD (base+45) []).take 2=[4,5] ∨
      (rows.getD (base+45) []).take 2=[4,7] := by
    rcases future.late_rows with low | high
    · exact Or.inl low.2.2.2
    · exact Or.inr high.2.2.2
  exact {
    prior:=old,future:=⟨A,B,C,D,E,t,a,b,c,d,future⟩
    source_opposite:=source_sum,fourth37:=fourth37,pair41:=future.pair41,third41:=values.2
    cut41two:=future.cut41two,cut43two:=future.cut43two,cut43three:=future.cut43three,pair45:=pair45 }

theorem caps_low11_phase13_five_zero_forty_one_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0)
    (sixth17 : (rows.getD (base+17) []).getD 5 0=13)
    (fifth25 : (rows.getD (base+25) []).getD 4 0=9)
    (cut25 : highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 5=1)
    (large : (rows.getD (base+17) []).getD 9 0=4 ∨ (rows.getD (base+17) []).getD 9 0=9) :
    11≤width ∧
    highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 5+
      highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 5=1 ∧
    ((rows.getD (base+37) []).getD 3 0=7 ∨ (rows.getD (base+37) []).getD 3 0=8) ∧
    (rows.getD (base+41) []).take 2=[2,7] ∧
    LateThird ((rows.getD (base+41) []).getD 2 0) ∧
    highCarryAt (rows.getD (base+41) []) (scalarCarry (base+41)) 2=1 ∧
    highCarryAt (rows.getD (base+43) []) (scalarCarry (base+43)) 2=0 ∧
    highCarryAt (rows.getD (base+43) []) (scalarCarry (base+43)) 3=0 ∧
    ((rows.getD (base+45) []).take 2=[4,5] ∨ (rows.getD (base+45) []).take 2=[4,7]) := by
  have p:=(caps_low11_phase13_five_zero_forty_one_profile
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17).exceptional fifth25 cut25 large
  exact ⟨p.prior.width_eleven,p.source_opposite,p.fourth37,p.pair41,p.third41,
    p.cut41two,p.cut43two,p.cut43three,p.pair45⟩

#print axioms caps_phase33_seven_twelve_eight_five_future_profile
#print axioms caps_low11_phase13_five_zero_forty_one_profile
#print axioms caps_low11_phase13_five_zero_forty_one_ports
end W20ScalarT240.Terminal33SevenTwelveEightFiveFuture
